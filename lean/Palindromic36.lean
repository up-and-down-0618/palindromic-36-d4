module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation

public section
namespace Palindromic36
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial

abbrev I := Fin 4
abbrev V := I × I
abbrev Coord := I × I × I × I
abbrev Tensor (R : Type*) := Coord → R
abbrev Sq (R : Type*) := Matrix V V R

/-- The two flattenings have based row and column pairs of length sixteen. -/
def cut₀ {R : Type*} (T : Tensor R) : Sq R := fun i j => T (i.1,j.1,i.2,j.2)
def cut₁ {R : Type*} (T : Tensor R) : Sq R := fun i j => T (i.1,j.1,j.2,i.2)
def tau {R : Type*} (M : Sq R) : Sq R := fun i j => M (i.1,j.2) (j.1,i.2)
def flattenEquiv (R : Type*) : Tensor R ≃ Sq R where
  toFun := cut₁
  invFun M := fun s => M (s.1,s.2.2.2) (s.2.1,s.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def D4 {R : Type*} [Zero R] [One R] (a b c d : I) : R :=
  if a = b ∧ c = d then 1 else 0
def gate (R : Type*) [Zero R] [One R] : Tensor R := fun s => D4 s.1 s.2.1 s.2.2.1 s.2.2.2

theorem index_bridge {R : Type*} (T : Tensor R) :
    flattenEquiv R T = cut₁ T ∧ tau (flattenEquiv R T) = cut₀ T ∧ tau (tau (cut₀ T)) = cut₀ T :=
  ⟨rfl,rfl,rfl⟩

theorem gate_identity (R : Type*) [CommRing R] :
    cut₀ (gate R) = (1 : Sq R) ∧ cut₁ (gate R) = (1 : Sq R) := by
  constructor <;> ext ⟨a,c⟩ ⟨b,d⟩ <;>
    simp [cut₀,cut₁,gate,D4,Matrix.one_apply,Prod.ext_iff,eq_comm]

/-- Integer table. The factor index runs over U,V,W,Z, the degree over 0,1,2,
and the outer-product label over 0,1,2. Omitted entries are zero. -/
def entry : Fin 4 → Fin 3 → Fin 3 → I → I → ℤ
  | 0, 0, 0, 0, 0 => 1
  | 0, 1, 0, 2, 2 => -1
  | 0, 1, 1, 0, 2 => 1
  | 0, 1, 2, 2, 0 => 1
  | 0, 1, 2, 3, 2 => 1
  | 0, 2, 0, 1, 1 => 1
  | 0, 2, 1, 2, 3 => -1
  | 0, 2, 1, 3, 1 => -1
  | 0, 2, 2, 1, 3 => 1
  | 1, 0, 0, 1, 1 => 1
  | 1, 0, 1, 2, 3 => -1
  | 1, 0, 1, 3, 1 => -1
  | 1, 0, 2, 1, 3 => 1
  | 1, 1, 0, 3, 3 => 1
  | 1, 1, 1, 0, 2 => 1
  | 1, 1, 2, 2, 0 => 1
  | 1, 1, 2, 3, 2 => 1
  | 1, 2, 0, 0, 0 => 1
  | 2, 0, 0, 0, 1 => 1
  | 2, 1, 0, 2, 3 => 1
  | 2, 1, 1, 2, 1 => -1
  | 2, 1, 1, 3, 3 => 1
  | 2, 1, 2, 0, 3 => -1
  | 2, 2, 0, 1, 0 => -1
  | 2, 2, 1, 1, 2 => -1
  | 2, 2, 2, 2, 2 => -1
  | 2, 2, 2, 3, 0 => 1
  | 3, 0, 0, 1, 0 => -1
  | 3, 0, 1, 1, 2 => -1
  | 3, 0, 2, 2, 2 => -1
  | 3, 0, 2, 3, 0 => 1
  | 3, 1, 0, 3, 2 => 1
  | 3, 1, 1, 2, 1 => -1
  | 3, 1, 1, 3, 3 => 1
  | 3, 1, 2, 0, 3 => -1
  | 3, 2, 0, 0, 1 => 1
  | _, _, _, _, _ => 0

def tailZ : Tensor ℤ
  | (1,2,1,2) => 1
  | (1,2,3,0) => 1
  | (1,3,1,3) => 1
  | (1,3,2,0) => -1
  | (2,0,1,3) => 1
  | (2,0,2,0) => -1
  | (3,0,1,2) => -1
  | (3,0,3,0) => -1
  | _ => 0
def tail (R : Type*) [CommRing R] : Tensor R := fun s => (tailZ s : R)

abbrev Slot := Fin 4 × Fin 3 × Fin 3 × I × I
def entryAt (s : Slot) : ℤ := entry s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

theorem integer_table :
    Fintype.card Slot = 576 ∧
    (Finset.univ.filter (fun s : Slot => entryAt s ≠ 0)).card = 36 ∧
    (∀ s, entryAt s = -1 ∨ entryAt s = 0 ∨ entryAt s = 1) ∧
    (Finset.univ.filter (fun s : Coord => tailZ s ≠ 0)).card = 8 ∧
    (∀ s, tailZ s = -1 ∨ tailZ s = 0 ∨ tailZ s = 1) := by decide +kernel

private theorem signed_cast {R : Type*} [CommRing R] [Nontrivial R] (a : ℤ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) : (a : R) ≠ 0 ↔ a ≠ 0 := by
  rcases ha with rfl | rfl | rfl <;> simp

open scoped Classical in
theorem support_after_base_change (R : Type*) [CommRing R] [Nontrivial R] :
    (Finset.univ.filter (fun s : Slot => (entryAt s : R) ≠ 0)).card = 36 ∧
    (Finset.univ.filter (fun s : Coord => tail R s ≠ 0)).card = 8 := by
  have he (s : Slot) := signed_cast (R := R) _ (integer_table.2.2.1 s)
  have ht (s : Coord) := signed_cast (R := R) _ (integer_table.2.2.2.2 s)
  simpa only [he, tail, ht] using And.intro integer_table.2.1 integer_table.2.2.2.1

def quad {R : Type*} [CommRing R] (t : R) (v : Fin 3 → ℤ) : R :=
  v 0 + t * (v 1 : R) + t^2 * (v 2 : R)
def factor {R : Type*} [CommRing R] (t : R) (f : Fin 4) (k : Fin 3) (i : V) : R :=
  quad t (fun n => entry f n k i.1 i.2)
def P {R : Type*} [CommRing R] (t : R) : Tensor R := fun s =>
  ∑ k : Fin 3, factor t 0 k (s.1,s.2.2.1) * factor t 1 k (s.2.1,s.2.2.2)
def Q {R : Type*} [CommRing R] (t : R) : Tensor R := fun s =>
  ∑ k : Fin 3, factor t 2 k (s.1,s.2.2.2) * factor t 3 k (s.2.1,s.2.2.1)

/-- The five convolution coefficients of two quadratic factors. -/
def conv (u v : Fin 3 → ℤ) : Fin 5 → ℤ
  | 0 => u 0*v 0
  | 1 => u 0*v 1 + u 1*v 0
  | 2 => u 0*v 2 + u 1*v 1 + u 2*v 0
  | 3 => u 1*v 2 + u 2*v 1
  | 4 => u 2*v 2

def productCoeffs (f g : Fin 4) (k : Fin 3) (i j : V) : Fin 5 → ℤ :=
  conv (fun n => entry f n k i.1 i.2) (fun n => entry g n k j.1 j.2)
def partP (s : Coord) : Fin 5 → ℤ :=
  ∑ k : Fin 3, productCoeffs 0 1 k (s.1,s.2.2.1) (s.2.1,s.2.2.2)
def partQ (s : Coord) : Fin 5 → ℤ :=
  ∑ k : Fin 3, productCoeffs 2 3 k (s.1,s.2.2.2) (s.2.1,s.2.2.1)
def expected (s : Coord) : Fin 5 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => gate ℤ s
  | 3 => tailZ s
  | 4 => 0

theorem coefficient_certificate : ∀ s : Coord, ∀ n : Fin 5,
    partP s n + partQ s n = expected s n := by decide +kernel

def evalFive {R : Type*} [CommRing R] (t : R) : (Fin 5 → ℤ) →+ R where
  toFun u := ∑ n : Fin 5, (u n : R) * t^(n:ℕ)
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

private theorem expand_product {R : Type*} [CommRing R] (t : R) (u v : Fin 3 → ℤ) :
    quad t u * quad t v = evalFive t (conv u v) := by
  simp [quad, evalFive, Fin.sum_univ_succ, conv]
  ring

private theorem eval_P {R : Type*} [CommRing R] (t : R) (s : Coord) :
    evalFive t (partP s) = P t s := by
  simp only [partP, map_sum, productCoeffs, ← expand_product, P, factor]
private theorem eval_Q {R : Type*} [CommRing R] (t : R) (s : Coord) :
    evalFive t (partQ s) = Q t s := by
  simp only [partQ, map_sum, productCoeffs, ← expand_product, Q, factor]

private theorem cast_gate {R : Type*} [CommRing R] (s : Coord) : (gate ℤ s : R) = gate R s := by
  unfold gate D4
  split <;> simp

theorem parametric_identity {R : Type*} [CommRing R] (t : R) (s : Coord) :
    P t s + Q t s = t^2 * gate R s + t^3 * tail R s := by
  rw [← eval_P, ← eval_Q, ← map_add]
  have e : partP s + partQ s = expected s := funext (coefficient_certificate s)
  rw [e]
  simp [evalFive,expected,Fin.sum_univ_succ,tail,cast_gate,mul_comm]

theorem polynomial_identity (R : Type*) [CommRing R] (s : Coord) :
    P (X : Polynomial R) s + Q X s =
      X^2 * C (gate R s) + X^3 * C (tail R s) := by
  simpa [gate,D4,tail,apply_ite C] using parametric_identity (X : Polynomial R) s

theorem all_coefficients (R : Type*) [CommRing R] (s : Coord) (n : ℕ) :
    (P (X : Polynomial R) s + Q X s).coeff n =
      (if n=2 then gate R s else 0) + (if n=3 then tail R s else 0) := by
  rw [polynomial_identity]
  simp [mul_comm (X^2),mul_comm (X^3)]

def centerZ (s : Coord) : ℤ := if s = (0,1,0,1) then 1 else 0
private theorem center_table : ∀ s : Coord, partP s 0 = centerZ s ∧ partQ s 0 = -centerZ s := by
  decide +kernel

theorem centers (R : Type*) [CommRing R] (s : Coord) :
    P (0:R) s = (centerZ s : R) ∧ Q (0:R) s = -(centerZ s : R) := by
  rw [← eval_P, ← eval_Q]
  simp [evalFive,Fin.sum_univ_succ,(center_table s).1,(center_table s).2]

theorem map_construction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (s : Coord) :
    f (P t s) = P (f t) s ∧ f (Q t s) = Q (f t) s := by
  simp [P,Q,factor,quad]

theorem polynomial_centers (R : Type*) [CommRing R] (s : Coord) :
    (P (X : Polynomial R) s).coeff 0 = (centerZ s : R) ∧
    (Q (X : Polynomial R) s).coeff 0 = -(centerZ s : R) := by
  have h := map_construction (evalRingHom (0:R)) X s
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
  change evalRingHom (0:R) _ = _ ∧ evalRingHom (0:R) _ = _
  rw [h.1,h.2]
  simpa only [coe_evalRingHom,eval_X] using centers R s

theorem nonzero_unit_center (R : Type*) [CommRing R] [Nontrivial R] :
    P (0:R) (0,1,0,1) = 1 ∧ P (0:R) (0,1,0,1) ≠ 0 := by
  have h : P (0:R) (0,1,0,1) = 1 := by simpa [centerZ] using (centers R (0,1,0,1)).1
  exact ⟨h,h.trans_ne one_ne_zero⟩

theorem primitive_scale :
    ((P (X : Polynomial ℤ) (0,0,0,0) + Q X (0,0,0,0)).coeff 2 = 1) ∧
    ∀ c : ℕ, 0 < c → 1 ≤ c := by
  exact ⟨by rw [all_coefficients]; decide +kernel,fun _ h => h⟩

def leftMat {R : Type*} [CommRing R] (t : R) (f : Fin 4) : Matrix V (Fin 3) R :=
  fun i k => factor t f k i
def rightMat {R : Type*} [CommRing R] (t : R) (f : Fin 4) : Matrix (Fin 3) V R :=
  fun k i => factor t f k i

theorem factorizations {R : Type*} [CommRing R] (t : R) :
    cut₀ (P t) = leftMat t 0 * rightMat t 1 ∧
    cut₁ (Q t) = leftMat t 2 * rightMat t 3 := ⟨rfl,rfl⟩

theorem pivot_minors {R : Type*} [CommRing R] (t : R) :
    ((cut₀ (P t)).submatrix ![(0,0),(0,2),(2,0)] ![(1,1),(2,3),(1,3)]).det = -t^2 ∧
    ((cut₁ (Q t)).submatrix ![(0,1),(3,3),(0,3)] ![(1,0),(1,2),(3,0)]).det = -t^2 := by
  constructor
  · simp [Matrix.det_fin_three,Matrix.submatrix,cut₀,P,factor,quad,entry,Fin.sum_univ_succ]
    ring
  · simp [Matrix.det_fin_three,Matrix.submatrix,cut₁,Q,factor,quad,entry,Fin.sum_univ_succ]
    ring

private theorem scaled_rank_bound {K : Type*} [Field K] (z : K)
    (A : Matrix V (Fin 3) K) (B : Matrix (Fin 3) V K) : (z • (A*B)).rank ≤ 3 := by
  rw [← Matrix.smul_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (Matrix.rank_le_card_width (z • A)))

theorem specialized_ranks {K : Type*} [Field K] (t z : K) :
    (cut₀ (fun i => z*P t i)).rank ≤ 3 ∧ (cut₁ (fun i => z*Q t i)).rank ≤ 3 := by
  change (z • cut₀ (P t)).rank ≤ 3 ∧ (z • cut₁ (Q t)).rank ≤ 3
  rw [(factorizations t).1, (factorizations t).2]
  exact ⟨scaled_rank_bound _ _ _, scaled_rank_bound _ _ _⟩

/-- The Boolean selects cut zero (false) or cut one (true). -/
def flat {R : Type*} (b : Bool) (T : Tensor R) : Sq R := if b then cut₁ T else cut₀ T
def grade : Bool → V → Fin 3
  | false, (0,0) => 2
  | false, (0,2) => 1
  | false, (0,3) => 1
  | false, (2,0) => 1
  | false, (2,2) => 1
  | false, (3,0) => 1
  | false, (3,3) => 1
  | true, (0,1) => 2
  | true, (0,2) => 1
  | true, (0,3) => 1
  | true, (2,1) => 1
  | true, (2,3) => 1
  | true, (3,1) => 1
  | true, (3,2) => 1
  | _, _ => 0

def squareEntry (b : Bool) : Sq ℤ := fun i j =>
  if b then (if i=(1,0) ∧ j=(0,1) then 2 else 0)
  else (if i=(1,1) ∧ j=(0,0) then -2 else 0)

private def tailTests (a : Bool × V × V) : Bool :=
  decide (grade a.1 a.2.2 ≤ grade a.1 a.2.1 → flat a.1 tailZ a.2.1 a.2.2 = 0) &&
  decide ((flat a.1 tailZ * flat a.1 tailZ : Sq ℤ) a.2.1 a.2.2 = squareEntry a.1 a.2.1 a.2.2)

private theorem tailTests_pass : ∀ a : Bool × V × V, tailTests a = true := by decide +kernel

private theorem graded_table (b : Bool) (i j : V) :
    grade b j ≤ grade b i → flat b tailZ i j = 0 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (tailTests_pass (b,i,j))).1

private theorem square_table (b : Bool) (i j : V) :
    ((flat b tailZ)^2 : Sq ℤ) i j = squareEntry b i j := by
  rw [pow_two]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (tailTests_pass (b,i,j))).2

private theorem annihilator_table : ∀ (b : Bool) (i j : V),
    (squareEntry b * flat b tailZ : Sq ℤ) i j = 0 := by
  intro b; cases b <;> decide +kernel

private theorem cast_tail_matrix (R : Type*) [CommRing R] (b : Bool) :
    (Int.castRingHom R).mapMatrix (flat b tailZ) = flat b (tail R) := by
  cases b <;> rfl

theorem tail_square {R : Type*} [CommRing R] (b : Bool) (i j : V) :
    ((flat b (tail R))^2) i j = (squareEntry b i j : R) := by
  have h : (flat b tailZ)^2 = squareEntry b := Matrix.ext (square_table b)
  have hm := congrArg ((Int.castRingHom R).mapMatrix (m := V)) h
  rw [map_pow,cast_tail_matrix] at hm
  exact congrFun (congrFun hm i) j

theorem nilpotent_cuts (R : Type*) [CommRing R] (b : Bool) : (flat b (tail R))^3 = 0 := by
  have hs : (flat b tailZ)^2 = squareEntry b := Matrix.ext (square_table b)
  have hz : (flat b tailZ)^3 = 0 := by
    rw [pow_succ,hs]
    exact Matrix.ext (annihilator_table b)
  have hm := congrArg ((Int.castRingHom R).mapMatrix (m := V)) hz
  rwa [map_pow,map_zero,cast_tail_matrix] at hm

private theorem grade_zero {R : Type*} [CommRing R] (b : Bool) (i j : V)
    (h : grade b j ≤ grade b i) : flat b (tail R) i j = 0 := by
  have hz := congrArg (Int.castRingHom R) (graded_table b i j h)
  cases b <;> simpa [flat,cut₀,cut₁,tail] using hz

private theorem graded_det {R : Type*} [CommRing R] (b : Bool) (t : R) :
    (1 + t • flat b (tail R) : Sq R).det = 1 := by
  classical
  let M : Sq R := 1 + t • flat b (tail R)
  have htri : M.BlockTriangular (grade b) := by
    intro i j h
    have hij : i ≠ j := by rintro rfl; exact (lt_irrefl _ h)
    simp [M,hij,grade_zero b i j h.le]
  have block (k : Fin 3) : M.toSquareBlock (grade b) k = 1 := by
    ext i j
    have he : grade b (j : V) ≤ grade b (i : V) := by rw [i.property,j.property]
    change (1 : Sq R) i.val j.val + t * flat b (tail R) i.val j.val = (1 : Matrix _ _ R) i j
    rw [grade_zero b _ _ he, mul_zero, add_zero]
    simp [Matrix.one_apply,Subtype.ext_iff]
  change M.det = 1
  rw [htri.det_fintype]
  simp [block]

theorem unipotent_determinants {R : Type*} [CommRing R] (t : R) (b : Bool) :
    (flat b (fun i => gate R i + t * tail R i)).det = 1 := by
  have hg : flat b (gate R) = 1 := by
    cases b
    · exact (gate_identity R).1
    · exact (gate_identity R).2
  have e : flat b (fun i => gate R i + t * tail R i) = flat b (gate R) + t • flat b (tail R) := by
    cases b <;> rfl
  rw [e,hg,graded_det]

theorem characteristic_two_square (b : Bool) : (flat b (tail (ZMod 2)))^2 = 0 := by
  ext i j
  rw [tail_square]
  have ht : (2 : ZMod 2) = 0 := by decide +kernel
  cases b <;> simp [squareEntry,apply_ite,ht]

theorem characteristic_two (s : Coord) :
    P (X : Polynomial (ZMod 2)) s + Q X s = X^2*C (gate (ZMod 2) s) + X^3*C (tail (ZMod 2) s) ∧
    P (0 : ZMod 2) (0,1,0,1) ≠ 0 :=
  ⟨polynomial_identity _ _,(nonzero_unit_center _).2⟩
theorem characteristic_three (s : Coord) :
    P (X : Polynomial (ZMod 3)) s + Q X s = X^2*C (gate (ZMod 3) s) + X^3*C (tail (ZMod 3) s) ∧
    P (0 : ZMod 3) (0,1,0,1) ≠ 0 :=
  ⟨polynomial_identity _ _,(nonzero_unit_center _).2⟩

/-- The vanishing-ideal formulation of geometric closure over an infinite field. -/
theorem geometric_border {K : Type*} [Field K] [Infinite K] (F : MvPolynomial Coord K)
    (h : ∀ A B : Tensor K, (cut₀ A).rank ≤ 3 → (cut₁ B).rank ≤ 3 → MvPolynomial.eval (A+B) F = 0) :
    MvPolynomial.eval (gate K) F = 0 := by
  let curve : Coord → Polynomial K := fun i => C (gate K i) + X*C (tail K i)
  let g := MvPolynomial.eval₂Hom C curve F
  have ev (t : K) : g.eval t = MvPolynomial.eval (fun i => gate K i + t*tail K i) F := by
    change (evalRingHom t) (MvPolynomial.eval₂Hom C curve F) = _
    rw [MvPolynomial.map_eval₂Hom]
    have comp : (evalRingHom t).comp C = RingHom.id K := by ext z; simp
    rw [comp]
    change MvPolynomial.eval (fun i => (curve i).eval t) F = _
    have ec : (fun i => (curve i).eval t) = (fun i => gate K i + t*tail K i) := by
      funext i
      simp only [curve,eval_add,eval_mul,eval_C,eval_X]
    rw [ec]
  have zero_at (t : K) (ht : t ≠ 0) : g.eval t = 0 := by
    rw [ev]
    let z := (t^2)⁻¹
    obtain ⟨hr,hs⟩ := specialized_ranks t z
    have e : (fun i => z*P t i) + (fun i => z*Q t i) = fun i => gate K i + t*tail K i := by
      funext i
      change z*P t i + z*Q t i = _
      rw [← mul_add,parametric_identity]
      have hh : t^2*gate K i + t^3*tail K i = t^2*(gate K i + t*tail K i) := by ring
      rw [hh,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 ht),one_mul]
    rw [← e]
    exact h _ _ hr hs
  have hprod : (X : Polynomial K)*g = 0 := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp [zero_at t ht]
  have hg := (mul_eq_zero.mp hprod).resolve_left X_ne_zero
  simpa [hg] using (ev 0).symm

/-- Integral exact witness for the upper half of the order-four five-versus-three gap. -/
def exactThree : Fin 3 → V → ℤ
  | 0, (0,1) => 1
  | 0, (1,0) => -1
  | 0, (3,3) => 1
  | 1, (0,2) => 1
  | 1, (2,0) => -1
  | 2, (1,2) => 1
  | 2, (2,1) => -1
  | _, _ => 0
def exactFive : Fin 5 → V → ℤ
  | 0, (0,0) => 1
  | 0, (1,1) => 1
  | 0, (2,2) => 1
  | 1, (0,3) => 1
  | 1, (3,1) => -1
  | 2, (1,3) => 1
  | 2, (3,0) => 1
  | 3, (2,3) => 1
  | 4, (3,2) => 1
  | _, _ => 0
def gram {n : ℕ} (R : Type*) [CommRing R] (v : Fin n → V → ℤ) : Sq R :=
  fun i j => ∑ k : Fin n, (v k i : R) * (v k j : R)
def exactA (R : Type*) [CommRing R] : Tensor R := fun s =>
  gram R exactThree (s.1,s.2.2.1) (s.2.1,s.2.2.2)
def exactB (R : Type*) [CommRing R] : Tensor R := fun s =>
  gram R exactFive (s.1,s.2.2.2) (s.2.1,s.2.2.1)
private def witnessCheck (s : Coord) : Bool :=
  let u (k : Fin 3) := exactThree k (s.1,s.2.2.1) * exactThree k (s.2.1,s.2.2.2)
  let v (k : Fin 5) := exactFive k (s.1,s.2.2.2) * exactFive k (s.2.1,s.2.2.1)
  (u 0 + (u 1 + u 2) + (v 0 + (v 1 + (v 2 + (v 3 + v 4))))) == gate ℤ s
private theorem witness_check : ∀ s, witnessCheck s = true := by decide +kernel
private theorem integral_exact_sum (s : Coord) : exactA ℤ s + exactB ℤ s = gate ℤ s := by
  have h := beq_iff_eq.mp (witness_check s)
  simpa [exactA,exactB,gram,Fin.sum_univ_succ] using h
theorem exact_sum (R : Type*) [CommRing R] : exactA R + exactB R = gate R := by
  funext s
  have h := congrArg (Int.castRingHom R) (integral_exact_sum s)
  simpa [exactA,exactB,gram,cast_gate] using h
private theorem gram_rank {n : ℕ} (K : Type*) [Field K] (v : Fin n → V → ℤ) :
    (gram K v).rank ≤ n := by
  let A : Matrix V (Fin n) K := fun i k => (v k i : K)
  let B : Matrix (Fin n) V K := fun k j => (v k j : K)
  change (A*B).rank ≤ n
  exact (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin n))
theorem exact_three_five (K : Type*) [Field K] :
    exactA K + exactB K = gate K ∧ (cut₀ (exactA K)).rank ≤ 3 ∧ (cut₁ (exactB K)).rank ≤ 5 := by
  have h₀ : cut₀ (exactA K) = gram K exactThree := by ext i j; rfl
  have h₁ : cut₁ (exactB K) = gram K exactFive := by ext i j; rfl
  rw [h₀,h₁]
  exact ⟨exact_sum K, gram_rank K exactThree, gram_rank K exactFive⟩

/-- A sparse change of columns reduces the full pencil determinant to a diagonal
three-by-three determinant. Everything below takes place in the coefficient ring. -/
private def lf (b : Bool) : Fin 4 := if b then 2 else 0
private def rf (b : Bool) : Fin 4 := if b then 3 else 1
private def transport : Bool → Fin 3 → Fin 3 → V → ℤ
  | false, 0, 0, (0,0) => 1
  | false, 1, 0, (3,3) => 1
  | false, 1, 1, (0,2) => 1
  | false, 1, 2, (2,0) => 1
  | false, 1, 2, (3,2) => 1
  | false, 2, 1, (2,3) => -1
  | true, 0, 0, (0,1) => 1
  | true, 1, 0, (3,2) => 1
  | true, 1, 1, (2,1) => -1
  | true, 1, 1, (3,3) => 1
  | true, 1, 2, (0,3) => -1
  | true, 2, 2, (2,2) => -1
  | _, _, _, _ => 0
private def trMat {R : Type*} [CommRing R] (b : Bool) (t : R) : Matrix V (Fin 3) R :=
  fun i k => quad t (fun n => transport b n k i)
private def shear {R : Type*} [CommRing R] (b : Bool) (t : R) : Sq R := 1 + t • flat b (tail R)
private def shearCo (b : Bool) (i j : V) : Fin 3 → ℤ :=
  ![if i=j then 1 else 0, flat b tailZ i j, 0]
private def oneQuad : Fin 3 → ℤ := ![1,0,0]
private def diagCo (i j : Fin 3) : Fin 5 → ℤ
  | 2 => if i=j then 2 else 0
  | _ => 0

private def columnTest (a : Bool × V × Fin 3 × Fin 5) : Bool :=
  let (b,i,k,n) := a
  decide ((∑ j : V, conv (shearCo b i j) (fun h => transport b h k j) n) =
    conv oneQuad (fun h => entry (lf b) h k i.1 i.2) n)
private def innerTest (a : Bool × Fin 3 × Fin 3 × Fin 5) : Bool :=
  let (b,k,l,n) := a
  decide ((∑ j : V, conv (fun h => entry (rf b) h k j.1 j.2) (fun h => transport b h l j) n) = diagCo k l n)

private theorem column_pass : ∀ a, columnTest a = true := by decide +kernel
private theorem inner_pass : ∀ a, innerTest a = true := by decide +kernel

private theorem quad_shear {R : Type*} [CommRing R] (b : Bool) (t : R) (i j : V) :
    quad t (shearCo b i j) = shear b t i j := by
  by_cases hij : i = j <;> cases b <;>
    simp [quad,shearCo,shear,flat,cut₀,cut₁,tail,hij]

private theorem transport_columns {R : Type*} [CommRing R] (b : Bool) (t : R) :
    shear b t * trMat b t = leftMat t (lf b) := by
  ext i k
  have e : (∑ j : V, conv (shearCo b i j) (fun h => transport b h k j)) =
      conv oneQuad (fun h => entry (lf b) h k i.1 i.2) := by
    funext n
    simp only [Finset.sum_apply]
    exact of_decide_eq_true (column_pass (b,i,k,n))
  have h := congrArg (evalFive t) e
  simp only [map_sum,← expand_product,quad_shear] at h
  simpa [Matrix.mul_apply,trMat,leftMat,factor,oneQuad,quad] using h

private theorem reduced_diagonal {R : Type*} [CommRing R] (b : Bool) (t : R) :
    rightMat t (rf b) * trMat b t = (2*t^2) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext k l
  have e : (∑ j : V, conv (fun h => entry (rf b) h k j.1 j.2)
      (fun h => transport b h l j)) = diagCo k l := by
    funext n
    simp only [Finset.sum_apply]
    exact of_decide_eq_true (inner_pass (b,k,l,n))
  have h := congrArg (evalFive t) e
  simp only [map_sum,← expand_product] at h
  simp only [Matrix.mul_apply,rightMat,trMat,factor,Matrix.smul_apply,smul_eq_mul]
  rw [h]
  by_cases he : k=l <;> simp [evalFive,diagCo,Fin.sum_univ_succ,Matrix.one_apply,he]

private theorem scalar_update {R : Type*} [CommRing R] (s w e : R)
    (T : Matrix V (Fin 3) R) (B : Matrix (Fin 3) V R) (hBT : B*T = e • (1 : Matrix (Fin 3) (Fin 3) R)) :
    (s • (1 : Sq R) + w • (T*B)).det = s^13*(s+w*e)^3 := by
  have hc := Matrix.charpoly_mul_comm_of_le ((-w) • T) B (by decide +kernel)
  have hh := congrArg (Polynomial.eval s) hc
  rw [eval_mul,eval_pow,eval_X,Matrix.eval_charpoly,Matrix.eval_charpoly] at hh
  have sc (ι : Type) [Fintype ι] [DecidableEq ι] :
      Matrix.scalar ι s = s • (1 : Matrix ι ι R) := (Matrix.smul_one_eq_diagonal _).symm
  rw [sc,sc,Matrix.smul_mul,Matrix.mul_smul,hBT,neg_smul,sub_neg_eq_add,
    neg_smul,sub_neg_eq_add,smul_smul,← add_smul,Matrix.det_smul,Matrix.det_one,mul_one] at hh
  exact hh

private theorem flat_add {R : Type*} [CommRing R] (b : Bool) (A B : Tensor R) :
    flat b (A+B) = flat b A + flat b B := by cases b <;> rfl
private theorem flat_scale {R : Type*} [CommRing R] (b : Bool) (s : R) (A : Tensor R) :
    flat b (s • A) = s • flat b A := by cases b <;> rfl
private theorem total_matrix {R : Type*} [CommRing R] (b : Bool) (t : R) :
    flat b (P t) + flat b (Q t) = t^2 • shear b t := by
  have e : P t + Q t = t^2 • (gate R + t • tail R) := by
    funext i
    change P t i + Q t i = t^2 * (gate R i + t*tail R i)
    rw [parametric_identity]; ring
  have h := congrArg (flat b) e
  rw [flat_add,flat_scale,flat_add,flat_scale] at h
  have hg : flat b (gate R) = 1 := by
    cases b
    · exact (gate_identity R).1
    · exact (gate_identity R).2
  rwa [hg] at h

private theorem one_pencil {R : Type*} [CommRing R] (b : Bool) (t u v : R) (L H : Sq R)
    (hL : L = leftMat t (lf b)*rightMat t (rf b)) (hsum : L+H = t^2 • shear b t) :
    (u • L + v • H).det = t^32*v^13*(2*u-v)^3 := by
  have form : u • L + v • H = shear b t *
      ((v*t^2) • (1 : Sq R) + (u-v) • (trMat b t * rightMat t (rf b))) := by
    calc
      _ = v • (L+H) + (u-v) • L := by rw [smul_add,sub_smul]; abel
      _ = _ := by
        rw [hsum,smul_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
          Matrix.mul_smul,← Matrix.mul_assoc,transport_columns,← hL]
  rw [form,Matrix.det_mul,show (shear b t).det = 1 from graded_det b t,one_mul,
    scalar_update _ _ _ _ _ (reduced_diagonal b t)]
  ring

theorem pencil_determinants {R : Type*} [CommRing R] (t x y : R) :
    (cut₀ (x • P t + y • Q t)).det = t^32*y^13*(2*x-y)^3 ∧
    (cut₁ (x • P t + y • Q t)).det = -(t^32*x^13*(x-2*y)^3) := by
  constructor
  · exact one_pencil false t x y (cut₀ (P t)) (cut₀ (Q t)) (factorizations t).1 (total_matrix false t)
  · have hs : cut₁ (Q t) + cut₁ (P t) = t^2 • shear true t := by
      rw [add_comm]; exact total_matrix true t
    have h := one_pencil true t y x (cut₁ (Q t)) (cut₁ (P t)) (factorizations t).2 hs
    change (x • cut₁ (P t) + y • cut₁ (Q t)).det = _
    rw [add_comm,h]; ring

end Palindromic36
