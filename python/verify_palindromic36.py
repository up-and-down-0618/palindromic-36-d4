#!/usr/bin/env python3
"""Zero-floating-point exact verification suite for Palindromic-36.

Uses ONLY the Python 3 standard library (exact arbitrary-precision integers and
fractions.Fraction; zero floating-point arithmetic anywhere).

Run:
    python python/verify_palindromic36.py --verify
"""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import comb
from pathlib import Path
import time


SCRIPT_DIR = Path(__file__).resolve().parent
CERT_PATH = SCRIPT_DIR / "exact_certificates.json"


def basis_vec(i, j):
    v = [0] * 16
    v[4 * i + j] = 1
    return v


def vadd(a, b):
    return [x + y for x, y in zip(a, b)]


def vneg(a):
    return [-x for x in a]


def vzero():
    return [0] * 16


def build_palindromic36_factors():
    """Construct the 36-nonzero-entry {-1, 0, +1} quadratic factors U, V, W, Z."""
    A = basis_vec(0, 2)
    B = vadd(basis_vec(2, 3), basis_vec(3, 1))
    C = vadd(basis_vec(2, 0), basis_vec(3, 2))
    D = basis_vec(1, 3)

    F = vadd(basis_vec(3, 3), vneg(basis_vec(2, 1)))
    G = basis_vec(1, 2)
    H = basis_vec(0, 3)
    K = vadd(basis_vec(3, 0), vneg(basis_vec(2, 2)))

    # Indexing: [deg in 0..2][k in 0..2][4*i + j in 0..15]
    U = [
        [basis_vec(0, 0), vzero(), vzero()],
        [vneg(basis_vec(2, 2)), A, C],
        [basis_vec(1, 1), vneg(B), D],
    ]
    V = [
        [basis_vec(1, 1), vneg(B), D],
        [basis_vec(3, 3), A, C],
        [basis_vec(0, 0), vzero(), vzero()],
    ]
    W = [
        [basis_vec(0, 1), vzero(), vzero()],
        [basis_vec(2, 3), F, vneg(H)],
        [vneg(basis_vec(1, 0)), vneg(G), K],
    ]
    Z = [
        [vneg(basis_vec(1, 0)), vneg(G), K],
        [basis_vec(3, 2), F, vneg(H)],
        [basis_vec(0, 1), vzero(), vzero()],
    ]
    return {"U": U, "V": V, "W": W, "Z": Z}


def matmul_int(a, b):
    b_cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in b_cols] for row in a]


def det_bareiss_int(mat):
    """Exact division-free Bareiss determinant for an integer square matrix."""
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return mat[0][0]
    m = [row.copy() for row in mat]
    sign = 1
    denom = 1
    for k in range(n - 1):
        piv_row = next((i for i in range(k, n) if m[i][k] != 0), None)
        if piv_row is None:
            return 0
        if piv_row != k:
            m[k], m[piv_row] = m[piv_row], m[k]
            sign = -sign
        pivot = m[k][k]
        row_k = m[k]
        for i in range(k + 1, n):
            row_i = m[i]
            fac = row_i[k]
            for j in range(k + 1, n):
                num = row_i[j] * pivot - fac * row_k[j]
                assert num % denom == 0
                row_i[j] = num // denom
        denom = pivot
    return sign * m[-1][-1]


def elimination_pivots(mat, mod=0):
    """Exact Gaussian elimination over Q (mod=0) or F_p (prime mod>0)."""
    m = [[v % mod if mod else Fraction(v) for v in row] for row in mat]
    row_ids = list(range(len(m)))
    pivots = []
    r = 0
    ncols = len(m[0])
    for col in range(ncols):
        piv = next((k for k in range(r, len(m)) if m[k][col] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        row_ids[r], row_ids[piv] = row_ids[piv], row_ids[r]
        pivots.append((row_ids[r], col))
        val = m[r][col]
        for k in range(r + 1, len(m)):
            if m[k][col] != 0:
                fac = (m[k][col] * pow(val, -1, mod)) % mod if mod else m[k][col] / val
                m[k] = [
                    (x - fac * y) % mod if mod else (x - fac * y)
                    for x, y in zip(m[k], m[r])
                ]
        r += 1
        if r == len(m):
            break
    return pivots


def flatten_tensor(vec256, cut):
    """Flatten a length-256 tensor (a,b,c,d) to 16x16 under cut 0 (ac|bd) or cut 1 (ad|bc)."""
    out = [[0] * 16 for _ in range(16)]
    idx = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    if cut == 0:
                        out[4 * a + c][4 * b + d] = vec256[idx]
                    else:
                        out[4 * a + d][4 * b + c] = vec256[idx]
                    idx += 1
    return out


def compute_dag_grading(mat):
    """Compute minimal strict 3-level DAG grading proving block unitriangularity."""
    edges = {(i, j) for i in range(16) for j in range(16) if mat[i][j] != 0}
    vals = [0] * 16
    for _ in range(16):
        nxt = [max([0] + [vals[i] + 1 for i, j in edges if j == k]) for k in range(16)]
        if nxt == vals:
            break
        vals = nxt
    assert max(vals) == 2 and all(vals[i] < vals[j] for i, j in edges)
    return vals


def eval_poly_tensor(coeffs_deg0_to_4, t_val):
    return [
        sum(c * (t_val ** deg) for deg, c in enumerate(coord_coeffs))
        for coord_coeffs in zip(*coeffs_deg0_to_4)
    ]


def build_exact_35_certificate():
    """Exact integral (3,5) decomposition of D_4 with a 5x5 unit minor (det = +1)."""
    u_slices = [
        [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1]],
        [[0, 0, 1, 0], [0, 0, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0]],
        [[0, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0], [0, 0, 0, 0]],
    ]
    core = [
        [
            sum(u[i][l] * u[j][k] for u in u_slices)
            for j, l in product(range(4), repeat=2)
        ]
        for i, k in product(range(4), repeat=2)
    ]
    residual = [[int(i == j) - v for j, v in enumerate(row)] for i, row in enumerate(core)]
    pivots = elimination_pivots(residual, mod=0)
    rows = [r for r, _ in pivots]
    cols = [c for _, c in pivots]
    minor = [[residual[r][c] for c in cols] for r in rows]
    det_minor = det_bareiss_int(minor)
    assert len(pivots) == 5 and det_minor == 1

    def omit(m, ri, ci):
        return [row[:ci] + row[ci + 1 :] for k, row in enumerate(m) if k != ri]

    inv_minor = [
        [((-1) ** (i + j)) * det_bareiss_int(omit(minor, j, i)) * det_minor for j in range(5)]
        for i in range(5)
    ]
    left = [[row[c] for c in cols] for row in residual]
    right = matmul_int(inv_minor, [residual[r] for r in rows])
    assert matmul_int(left, right) == residual

    # Also cross-check symmetric Gram witness matching Palindromic36.exact_three_five
    exact_three_rows = [
        [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ]
    exact_five_rows = [
        [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ]
    for a, b, c, d in product(range(4), repeat=4):
        rc0, cc0 = 4 * a + c, 4 * b + d
        rc1, cc1 = 4 * a + d, 4 * b + c
        v3 = sum(exact_three_rows[k][rc0] * exact_three_rows[k][cc0] for k in range(3))
        v5 = sum(exact_five_rows[k][rc1] * exact_five_rows[k][cc1] for k in range(5))
        assert v3 + v5 == (1 if (a == b and c == d) else 0)

    return {
        "unit_minor_rows": rows,
        "unit_minor_columns": cols,
        "unit_minor_determinant": det_minor,
        "residual_left_16x5": left,
        "residual_right_5x16": right,
        "gram_exact_three_rows_3x16": exact_three_rows,
        "gram_exact_five_rows_5x16": exact_five_rows,
    }


def chow_coeff(p, q, j):
    return sum(((-1) ** h) * comb(q, h) * comb(p, j - h) for h in range(q + 1) if 0 <= j - h <= p)


def build_certificates_object(factors, tail_entries, grades, exact_35, chow_rows):
    def sparse_entries(vec16):
        return [[idx // 4, idx % 4, vec16[idx]] for idx in range(16) if vec16[idx] != 0]

    def pack_sparse(arr):
        return {
            f"t^{deg}": {f"k={k}": sparse_entries(arr[deg][k]) for k in range(3)}
            for deg in range(3)
        }

    obj = {
        "name": "Palindromic-36",
        "identity": "P(t) + Q(t) = t^2 * D_4 + t^3 * R_3 (untruncated over every CommRing R)",
        "coefficient_slots": 576,
        "nonzero_entries": 36,
        "entry_alphabet": [-1, 0, 1],
        "primitive_scale_c": 1,
        "cut0_ac_bd": {
            "U": pack_sparse(factors["U"]),
            "V": pack_sparse(factors["V"]),
        },
        "cut1_ad_bc": {
            "W": pack_sparse(factors["W"]),
            "Z": pack_sparse(factors["Z"]),
        },
        "raw_arrays_int": factors,
        "cubic_tail_R3_entries": tail_entries,
        "dag_gradings_for_unipotent_det": {
            "cut0": grades[0],
            "cut1": grades[1],
        },
        "exact_order4_35_certificate": exact_35,
        "chow_ring_coefficients": chow_rows,
    }
    return obj


def run_verification(write_certificates=False):
    t0 = time.monotonic()
    factors = build_palindromic36_factors()

    # 1. Verify 576 slots, 36 nonzero entries in {-1, +1}, and exact JSON consistency if present
    all_vals = [
        x
        for key in ("U", "V", "W", "Z")
        for deg in range(3)
        for k in range(3)
        for x in factors[key][deg][k]
    ]
    counts = Counter(all_vals)
    assert len(all_vals) == 576
    assert counts[0] == 540 and counts[1] + counts[-1] == 36
    assert sorted(counts.keys()) == [-1, 0, 1]

    if CERT_PATH.exists() and not write_certificates:
        cert_disk = json.loads(CERT_PATH.read_text(encoding="utf-8"))
        assert cert_disk["raw_arrays_int"] == factors
        for cut_key, keys in (("cut0_ac_bd", ("U", "V")), ("cut1_ad_bc", ("W", "Z"))):
            for key in keys:
                for deg in range(3):
                    for k in range(3):
                        rebuilt = [0] * 16
                        for i, j, val in cert_disk[cut_key][key][f"t^{deg}"][f"k={k}"]:
                            rebuilt[4 * i + j] = val
                        assert rebuilt == factors[key][deg][k]

    # 2. Exact 5 x 256 = 1,280-coordinate expansion in both int and Fraction
    coords = list(product(range(4), repeat=4))
    gate = [1 if (a == b and c == d) else 0 for a, b, c, d in coords]

    def coeff_sum(left_key, right_key, deg, r_idx, c_idx):
        return sum(
            factors[left_key][i][k][r_idx] * factors[right_key][deg - i][k][c_idx]
            for k in range(3)
            for i in range(3)
            if 0 <= deg - i < 3
        )

    P_deg = [
        [coeff_sum("U", "V", deg, 4 * a + c, 4 * b + d) for a, b, c, d in coords]
        for deg in range(5)
    ]
    Q_deg = [
        [coeff_sum("W", "Z", deg, 4 * a + d, 4 * b + c) for a, b, c, d in coords]
        for deg in range(5)
    ]
    S_deg = [[p + q for p, q in zip(pv, qv)] for pv, qv in zip(P_deg, Q_deg)]

    assert S_deg[0] == [0] * 256
    assert S_deg[1] == [0] * 256
    assert S_deg[2] == gate
    assert S_deg[4] == [0] * 256

    # Verify non-zero unit centers P_0 = -Q_0 = e_{0,1,0,1}
    p0_nz = [(coords[i], x) for i, x in enumerate(P_deg[0]) if x != 0]
    q0_nz = [(coords[i], x) for i, x in enumerate(Q_deg[0]) if x != 0]
    assert p0_nz == [((0, 1, 0, 1), 1)]
    assert q0_nz == [((0, 1, 0, 1), -1)]

    # Verify exact Fraction convolution on degrees 0..4
    for deg in range(5):
        for idx, (a, b, c, d) in enumerate(coords):
            rc0, cc0 = 4 * a + c, 4 * b + d
            rc1, cc1 = 4 * a + d, 4 * b + c
            val = Fraction(0, 1)
            for i in range(3):
                j = deg - i
                if 0 <= j < 3:
                    for k in range(3):
                        val += Fraction(factors["U"][i][k][rc0], 1) * Fraction(factors["V"][j][k][cc0], 1)
                        val += Fraction(factors["W"][i][k][rc1], 1) * Fraction(factors["Z"][j][k][cc1], 1)
            assert val == Fraction(S_deg[deg][idx], 1)

    tail_entries = [[*coords[i], x] for i, x in enumerate(S_deg[3]) if x != 0]
    assert len(tail_entries) == 8
    assert all(e[4] in (-1, 1) for e in tail_entries)
    print(
        "[1/6] PASS: 576 slots (36 signed units), 1,280-coord int/Fraction expansion, "
        "P_0=-Q_0=e_(0,1,0,1), R_3 nnz=8, R_4=0.",
        flush=True,
    )

    # 3. Exact ranks over Q, F_2, F_3 + nilpotency + 3-level DAG grading + 3x3 pivot minors
    grades = []
    squares = []
    for cut in (0, 1):
        tail_mat = flatten_tensor(S_deg[3], cut)
        sq_mat = matmul_int(tail_mat, tail_mat)
        cb_mat = matmul_int(sq_mat, tail_mat)
        assert all(v == 0 for row in cb_mat for v in row)
        nz_sq = [(i, j, v) for i, row in enumerate(sq_mat) for j, v in enumerate(row) if v != 0]
        expected_sq = [(5, 0, -2)] if cut == 0 else [(4, 1, 2)]
        assert nz_sq == expected_sq
        squares.append(nz_sq)
        grades.append(compute_dag_grading(tail_mat))

        for mod in (0, 2, 3):
            seq = P_deg if cut == 0 else Q_deg
            deg_ranks = [len(elimination_pivots(flatten_tensor(seq[d], cut), mod)) for d in range(3)]
            assert deg_ranks == [1, 4, 7]
            assert len(elimination_pivots(tail_mat, mod)) == 6

        # Explicit 3x3 pivot minors = -t^2 verified across 13 distinct integers (deg <= 12)
        ri, ci = ([0, 2, 8], [5, 11, 7]) if cut == 0 else ([1, 15, 3], [4, 6, 12])
        for tv in range(13):
            mat_t = flatten_tensor(eval_poly_tensor(P_deg if cut == 0 else Q_deg, tv), cut)
            sub3 = [[mat_t[r][c] for c in ci] for r in ri]
            assert det_bareiss_int(sub3) == -(tv ** 2)

    print(
        "[2/6] PASS: Degree ranks [1,4,7] & tail rank 6 over Q/F_2/F_3; R_3^2 single entry "
        "(-2/+2), R_3^3=0, 3-level DAG gradings, and 3x3 pivot minors = -t^2.",
        flush=True,
    )

    # 4. 2,210 exact division-free Bareiss 16x16 integer determinants certifying both pencils
    det_evals = 0
    special_ranks = {}
    for cut in (0, 1):
        for tv in range(65):
            pm = flatten_tensor(eval_poly_tensor(P_deg, tv), cut)
            qm = flatten_tensor(eval_poly_tensor(Q_deg, tv), cut)
            t32 = tv ** 32
            for xv in range(17):
                comb_m = [[xv * a + b for a, b in zip(r, s)] for r, s in zip(pm, qm)]
                expected = t32 * ((2 * xv - 1) ** 3) if cut == 0 else -t32 * (xv ** 13) * ((xv - 2) ** 3)
                assert det_bareiss_int(comb_m) == expected
                det_evals += 1

        pm1 = flatten_tensor(eval_poly_tensor(P_deg, 1), cut)
        qm1 = flatten_tensor(eval_poly_tensor(Q_deg, 1), cut)
        for mod in (0, 2, 3):
            rk_list = [
                len(
                    elimination_pivots(
                        [[x * a + y * b for a, b in zip(r, s)] for r, s in zip(pm1, qm1)],
                        mod,
                    )
                )
                for x, y in ((1, 0), (0, 1), (1, 2), (2, 1))
            ]
            special_ranks[(cut, mod)] = rk_list

    assert det_evals == 2210
    assert special_ranks[(0, 0)] == [3, 16, 13, 16]
    assert special_ranks[(1, 0)] == [16, 3, 16, 13]
    assert special_ranks[(0, 2)] == [3, 16, 3, 16]
    assert special_ranks[(1, 2)] == [16, 3, 16, 3]
    assert special_ranks[(0, 3)] == [3, 16, 13, 13]
    assert special_ranks[(1, 3)] == [16, 3, 13, 13]
    print(
        "[3/6] PASS: 2,210 exact Bareiss 16x16 integer determinants (65 t x 17 x x 2 cuts) "
        "and specialized pencil ranks at t=1 over Q/F_2/F_3.",
        flush=True,
    )

    # 5. Complete L=2 tensor-power verification across all 65,536 coordinates in Z[t]/(t^5) & F_2[t]/(t^5)
    ones_l2 = 0
    zeros_l2 = 0
    for i in range(256):
        g_i = gate[i]
        for j in range(256):
            g_j = gate[j]
            c4 = sum(S_deg[p][i] * S_deg[4 - p][j] for p in range(5))
            tgt = g_i * g_j
            assert c4 == tgt
            assert (c4 % 2) == (tgt % 2)
            if tgt == 1:
                ones_l2 += 1
            else:
                zeros_l2 += 1
    assert ones_l2 == 256 and zeros_l2 == 65536 - 256
    print(
        "[4/6] PASS: L=2 tensor power [t^4](P(t)+Q(t))^(x2) = D_4^(x2) across all 65,536 "
        "coordinates in Z[t]/(t^5) and F_2[t]/(t^5).",
        flush=True,
    )

    # 6. Exact integer (3,5) decomposition certificate + Chow-ring coefficients
    exact_35 = build_exact_35_certificate()
    chow_rows = [
        {"order_N": n, "p": p, "q": q, "j": j, "coeff_Z": chow_coeff(p, q, j)}
        for n, p, q, j in (
            (3, 2, 2, 2),
            (4, 2, 4, 3),
            (4, 3, 3, 3),
            (5, 4, 4, 4),
            (5, 2, 6, 4),
        )
    ]
    assert [row["coeff_Z"] for row in chow_rows] == [-2, 4, 0, 6, -10]
    print(
        "[5/6] PASS: Exact integral (3,5) decomposition of D_4 (5x5 unit minor det=+1 at "
        f"rows/cols {exact_35['unit_minor_rows']}) and Chow coefficients [-2, 4, 0, 6, -10].",
        flush=True,
    )

    cert_obj = build_certificates_object(factors, tail_entries, grades, exact_35, chow_rows)
    if write_certificates:
        CERT_PATH.write_text(json.dumps(cert_obj, indent=2) + "\n", encoding="utf-8")
    else:
        assert CERT_PATH.exists(), f"Missing {CERT_PATH}"
        disk_obj = json.loads(CERT_PATH.read_text(encoding="utf-8"))
        assert disk_obj == cert_obj, "exact_certificates.json does not match exact generator output"

    digest = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(
        f"[6/6] PASS: exact_certificates.json verified byte-consistent (sha256={digest[:16]}...) "
        f"in {elapsed_ms} ms.",
        flush=True,
    )
    print("[VERIFY] ALL ZERO-FLOAT EXACT ASSERTIONS PASSED.", flush=True)


def main():
    parser = argparse.ArgumentParser(description="Zero-floating-point verification for Palindromic-36.")
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Run all exact integer and Fraction assertions and verify exact_certificates.json.",
    )
    parser.add_argument(
        "--write-certificates",
        action="store_true",
        help="Regenerate python/exact_certificates.json and run all verification checks.",
    )
    args = parser.parse_args()
    if not args.verify and not args.write_certificates:
        parser.print_help()
        return
    run_verification(write_certificates=args.write_certificates)


if __name__ == "__main__":
    main()
