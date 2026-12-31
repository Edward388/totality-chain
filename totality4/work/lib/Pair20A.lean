/-
  lib/Pair20A.lean — T46 shared library (G1547d4, discriminant −20): the two-form packages at a prime p = f₁(a, b)
  (π = a + b√−5 principal), p ∤ 10.

    f1_bound, f2_bound   f(x, y) = m ⇒ |x|, |y| ≤ m
    b_ndvd, a_ndvd       p ∤ b,  p ∤ a
    pairA11              FPair f₁ f₁ p   (A = π·, B = π̄·;  conjugate pair (a, −b))
    pairA22              FPair f₂ f₂ p   (A = comp12(a, b, ·), B = comp12c(a, b, ·);  conjugate pair swapped)
    rel11, rel22         p ∤ n ⇒ r₁(pn) = 2r₁(n), r₂(pn) = 2r₂(n);  r(p²m) + r(m) = 2r(pm)
  Cover identities (work/certs/g1547): f₁: b₂b₂′ = y²p − b²F, b·b₁ = yp − a·b₂;  f₂: b₂b₂′ = y²p − 2b²F, 2b·b₁ = yp − (a+b)b₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel

namespace LibPair20A
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp20 LibFormCount LibFormRel

theorem f1_bound (m : Nat) (x y : Int) (h : f1 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m :=
  LibNormP0B.N0_bound 4 m x y h

theorem f2_bound (m : Nat) (x y : Int) (h : f2 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : (m : Int) = ((x.natAbs * x.natAbs + (x + y).natAbs * (x + y).natAbs + 2 * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show (m : Int) = ((x.natAbs * x.natAbs : Nat) : Int) + ((x + y).natAbs * (x + y).natAbs : Nat) + 2 * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f2; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨?_, ?_⟩
  · rw [n1]; exact Nat.le_trans (le_sq' _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (by decide))) (Nat.le_add_left _ _)

theorem f1_s (k a b : Int) : f1 (k * a) (k * b) = k * k * f1 a b := by unfold f1; lib_int
theorem f2_s (k a b : Int) : f2 (k * a) (k * b) = k * k * f2 a b := by unfold f2; lib_int

section
variable {a b : Int} {p : Nat} (hp : f1 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (h5 : ¬ p ∣ 5)

include hp hp1 hP in
theorem b_ndvd : ¬ IDv (p : Int) b := LibNormP0C.v_ndvd (c' := 4) hp hp1 hP

include hp hp1 hP h5 in
theorem a_ndvd : ¬ IDv (p : Int) a := fun ha => by
  have h5b : IDv (p : Int) (5 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-a)) (by rw [← hp]; unfold f1; lib_int)
  cases euclid_int hP h5b with
  | inl h => exact h5 (idv_natAbs h)
  | inr h => exact b_ndvd hp hp1 hP ((euclid_int hP h).elim id id)

include hP h2 in
theorem two_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (2 * z) := fun h => by
  cases euclid_int hP h with
  | inl h' => exact h2 (idv_natAbs h')
  | inr h' => exact hz h'

theorem dB_t {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

def A11 (a b : Int) (x y : Int) : Int × Int := (x * a - 5 * (y * b), x * b + y * a)
def B11 (a b : Int) (x y : Int) : Int × Int := (x * a + 5 * (y * b), y * a - x * b)

include hp hp1 hP h2 h5 in
def pairA11 : FPair f1 f1 p where
  A := A11 a b
  B := B11 a b
  A' := A11 a (-b)
  B' := B11 a (-b)
  hp1 := hp1
  hP := hP
  hFb := f1_bound
  hGb := f1_bound
  hFs := f1_s
  hGs := f1_s
  hFA := fun x y => by show f1 (x * a - 5 * (y * b)) (x * b + y * a) = _; rw [← hp]; unfold f1; lib_int
  hGB := fun x y => by show f1 (x * a + 5 * (y * b)) (y * a - x * b) = _; rw [← hp]; unfold f1; lib_int
  hBA1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1 := fun k u v => by unfold A11; dsimp only; lib_int
  hA2 := fun k u v => by unfold A11; dsimp only; lib_int
  hFA' := fun x y => by show f1 (x * a - 5 * (y * -b)) (x * -b + y * a) = _; rw [← hp]; unfold f1; lib_int
  hGB' := fun x y => by show f1 (x * a + 5 * (y * -b)) (y * a - x * -b) = _; rw [← hp]; unfold f1; lib_int
  hBA1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1' := fun k u v => by unfold A11; dsimp only; lib_int
  hA2' := fun k u v => by unfold A11; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((y * a - x * b) * (y * a - x * -b)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold f1; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (x * a + 5 * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 5 * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (x * a + 5 * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 5 * (y * -b)) && dB p (y * a - x * -b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have ha := a_ndvd hp hp1 hP h5
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * a * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B11; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * a * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B11; dsimp only; lib_int)
    have h2a := two_ndvd hP h2 ha
    exact ⟨(euclid_int hP hx).resolve_left h2a, (euclid_int hP hy).resolve_left h2a⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (x * a + 5 * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (5 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (x * a + 5 * (y * -b)) && dB p (y * a - x * -b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(5 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a b) (by lib_int))]; rfl

def A22 (a b : Int) (x y : Int) : Int × Int := (a * x - b * x - 3 * (b * y), a * y + 2 * (b * x) + b * y)
def B22 (a b : Int) (x y : Int) : Int × Int := (a * x + b * x + 3 * (b * y), a * y - 2 * (b * x) - b * y)

include hp hp1 hP h2 h5 in
def pairA22 : FPair f2 f2 p where
  A := A22 a b
  B := B22 a b
  A' := A22 a (-b)
  B' := B22 a (-b)
  hp1 := hp1
  hP := hP
  hFb := f2_bound
  hGb := f2_bound
  hFs := f2_s
  hGs := f2_s
  hFA := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1 := fun k u v => by unfold A22; dsimp only; lib_int
  hA2 := fun k u v => by unfold A22; dsimp only; lib_int
  hFA' := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1' := fun k u v => by unfold A22; dsimp only; lib_int
  hA2' := fun k u v => by unfold A22; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := two_ndvd hP h2 (b_ndvd hp hp1 hP)
    have prod : IDv (p : Int) ((a * y - 2 * (b * x) - b * y) * (a * y - 2 * (-b * x) - -b * y)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(2 * (b * b)))) (by rw [← hp]; unfold f1 f2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (2 * b * (a * x + b * x + 3 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(a + b))) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + b * x + 3 * (b * y)) && dB p (a * y - 2 * (b * x) - b * y)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (2 * b * (a * x + -b * x + 3 * (-b * y))) :=
        idv_eq (idv_lin h' (idv_self (p : Int)) (a - b) (-y)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + -b * x + 3 * (-b * y)) && dB p (a * y - 2 * (-b * x) - -b * y)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have ha := a_ndvd hp hp1 hP h5
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * a * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B22; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * a * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B22; dsimp only; lib_int)
    have h2a := two_ndvd hP h2 ha
    exact ⟨(euclid_int hP hx).resolve_left h2a, (euclid_int hP hy).resolve_left h2a⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x + b * x + 3 * (b * y)) && dB p (a * y - 2 * (b * x) - b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (a - b) (-(2 * b))) (by lib_int))]; rfl
    · show (dB p (a * x + -b * x + 3 * (-b * y)) && dB p (a * y - 2 * (-b * x) - -b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a - b) (-(3 * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (a + b) (2 * b)) (by lib_int))]; rfl

include hp hp1 hP h2 h5 in
/-- **f₁-prime relations.** p = f₁(a, b), p ∤ 10: r_i(pn) + [p ∣ n] r_i(n/p) = 2 r_i(n) for both forms. -/
theorem relA (n : Nat) : RF f1 (p * n) + Cn (pairA11 hp hp1 hP h2 h5) n = RF f1 n + RF f1 n
    ∧ RF f2 (p * n) + Cn (pairA22 hp hp1 hP h2 h5) n = RF f2 n + RF f2 n :=
  ⟨rel _ n, rel _ n⟩

end

end LibPair20A

#print axioms LibPair20A.f2_bound
#print axioms LibPair20A.pairA11
#print axioms LibPair20A.pairA22
#print axioms LibPair20A.relA

#print axioms LibPair20A.f1_bound
#print axioms LibPair20A.f1_s
#print axioms LibPair20A.f2_s
#print axioms LibPair20A.b_ndvd
#print axioms LibPair20A.a_ndvd
#print axioms LibPair20A.two_ndvd
#print axioms LibPair20A.dB_t
