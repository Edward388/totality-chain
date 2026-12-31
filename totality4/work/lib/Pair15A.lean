/-
  lib/Pair15A.lean — T46 shared library (G1557c, discriminant −15): the two-form packages at a prime p = f₁(a, b)
  (π = a + bω principal, ω = (1 + √−15)/2, ω² = ω − 4), p ∤ 30.

    f1_bound, f2_bound   f(x, y) = m ⇒ |x|, |y| ≤ m
    s_ndvd               p ∤ 2a + b              ((2a + b)² + 15b² = 4p)
    pairA11              FPair f₁ f₁ p   (A = π·, B = π̄·;  π̄ = (a + b) − bω, conjugate pair (a + b, −b))
    pairA22              FPair f₂ f₂ p   (on I = (2, ω): β = 2u + vω, A = π·β, B = π̄·β)
    relA                 r_i(pn) + [p ∣ n] r_i(n/p) = 2 r_i(n) for both forms
  Cover identities: f₁: B₂B₂′ = y²p − b²F, b·B₁ = yp − (a + b)B₂;  f₂: B₂B₂′ = v²p − 2b²F, 2b·B₁ = vp − (a + b)B₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Root15
import lib.FormRel

namespace LibPair15A
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibSplit15 LibFormCount LibFormRel

theorem key {X m : Nat} (h : 15 * (X * X) ≤ 16 * m) : X ≤ m := by
  cases Nat.lt_or_ge m X with
  | inr h' => exact h'
  | inl h' =>
    exfalso
    have s1 : 15 * ((m + 1) * (m + 1)) ≤ 16 * m :=
      Nat.le_trans (Nat.mul_le_mul_left 15 (Nat.mul_le_mul h' h')) h
    rw [show 15 * ((m + 1) * (m + 1)) = 16 * m + (15 * (m * m) + 14 * m + 15) by lib_nat] at s1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) s1)

theorem f1_bound (m : Nat) (x y : Int) (h : f1 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((16 * m : Nat) : Int) = ((15 * (x.natAbs * x.natAbs) + (x + 8 * y).natAbs * (x + 8 * y).natAbs : Nat) : Int) := by
    show 16 * (m : Int) = 15 * ((x.natAbs * x.natAbs : Nat) : Int) + ((x + 8 * y).natAbs * (x + 8 * y).natAbs : Nat)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; unfold f1; lib_int
  have i2 : ((16 * m : Nat) : Int) = ((15 * (4 * (y.natAbs * y.natAbs)) + 4 * ((2 * x + y).natAbs * (2 * x + y).natAbs) : Nat) : Int) := by
    show 16 * (m : Int) = 15 * (4 * ((y.natAbs * y.natAbs : Nat) : Int)) + 4 * ((2 * x + y).natAbs * (2 * x + y).natAbs : Nat)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; unfold f1; lib_int
  have n1 := Int.ofNat.inj i1
  have n2 := Int.ofNat.inj i2
  refine ⟨key (by rw [n1]; exact Nat.le_add_right _ _), key (Nat.le_trans ?_ (by rw [n2]; exact Nat.le_add_right _ _))⟩
  exact Nat.mul_le_mul_left 15 (Nat.le_mul_of_pos_left _ (by decide))

theorem f2_bound (m : Nat) (x y : Int) (h : f2 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = ((3 * (x.natAbs * x.natAbs) + 3 * (y.natAbs * y.natAbs) + (x + y).natAbs * (x + y).natAbs : Nat) : Int) := by
    show 2 * (m : Int) = 3 * ((x.natAbs * x.natAbs : Nat) : Int) + 3 * ((y.natAbs * y.natAbs : Nat) : Int) + ((x + y).natAbs * (x + y).natAbs : Nat)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f2; lib_int
  have n1 := Int.ofNat.inj i1
  have kx : 2 * x.natAbs ≤ 2 * m := by
    rw [n1]
    exact Nat.le_trans (Nat.mul_le_mul (show 2 ≤ 3 by decide) (le_sq' _)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have ky : 2 * y.natAbs ≤ 2 * m := by
    rw [n1]
    exact Nat.le_trans (Nat.mul_le_mul (show 2 ≤ 3 by decide) (le_sq' _)) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  exact ⟨Nat.le_of_mul_le_mul_left kx (by decide), Nat.le_of_mul_le_mul_left ky (by decide)⟩

theorem f1_s (k a b : Int) : f1 (k * a) (k * b) = k * k * f1 a b := by unfold f1; lib_int
theorem f2_s (k a b : Int) : f2 (k * a) (k * b) = k * k * f2 a b := by unfold f2; lib_int

section
variable {a b : Int} {p : Nat} (hp : f1 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3) (h5 : ¬ p ∣ 5)

include hp hp1 hP in
theorem b_ndvd : ¬ IDv (p : Int) b := LibNormPiC.v_ndvd (c' := 3) hp hp1 hP

include hp hp1 hP h3 h5 in
theorem s_ndvd : ¬ IDv (p : Int) (2 * a + b) := fun hs => by
  have h15 : IDv (p : Int) (3 * (5 * (b * b))) :=
    idv_eq (idv_lin (idv_self (p : Int)) (idv_mul_l (2 * a + b) hs) 4 (-1)) (by rw [← hp]; unfold f1; lib_int)
  cases euclid_int hP h15 with
  | inl h => exact h3 (idv_natAbs h)
  | inr h =>
    cases euclid_int hP h with
    | inl h' => exact h5 (idv_natAbs h')
    | inr h' => exact b_ndvd hp hp1 hP ((euclid_int hP h').elim id id)

include hP h2 in
theorem two_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (2 * z) := fun h => by
  cases euclid_int hP h with
  | inl h' => exact h2 (idv_natAbs h')
  | inr h' => exact hz h'

theorem dB_t {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

def A11 (a b : Int) (x y : Int) : Int × Int := (a * x - 4 * (b * y), a * y + b * x + b * y)
def B11 (a b : Int) (x y : Int) : Int × Int := ((a + b) * x + 4 * (b * y), a * y - b * x)

include hp hp1 hP h3 h5 in
def pairA11 : FPair f1 f1 p where
  A := A11 a b
  B := B11 a b
  A' := A11 (a + b) (-b)
  B' := B11 (a + b) (-b)
  hp1 := hp1
  hP := hP
  hFb := f1_bound
  hGb := f1_bound
  hFs := f1_s
  hGs := f1_s
  hFA := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold f1; lib_int
  hGB := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1 := fun k u v => by unfold A11; dsimp only; lib_int
  hA2 := fun k u v => by unfold A11; dsimp only; lib_int
  hFA' := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold f1; lib_int
  hGB' := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1' := fun k u v => by unfold A11; dsimp only; lib_int
  hA2' := fun k u v => by unfold A11; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((a * y - b * x) * ((a + b) * y - -b * x)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold f1; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * ((a + b) * x + 4 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(a + b))) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b) * x + 4 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * ((a + b + -b) * x + 4 * (-b * y))) :=
        idv_eq (idv_lin h' (idv_self (p : Int)) a (-y)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b + -b) * x + 4 * (-b * y)) && dB p ((a + b) * y - -b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd hp hp1 hP h3 h5
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B11; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B11; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + 4 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (4 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p ((a + b + -b) * x + 4 * (-b * y)) && dB p ((a + b) * y - -b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(4 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx (a + b) b) (by lib_int))]; rfl

def A22 (a b : Int) (u v : Int) : Int × Int := (a * u - 2 * (b * v), a * v + 2 * (b * u) + b * v)
def B22 (a b : Int) (u v : Int) : Int × Int := ((a + b) * u + 2 * (b * v), a * v - 2 * (b * u))

include hp hp1 hP h2 h3 h5 in
def pairA22 : FPair f2 f2 p where
  A := A22 a b
  B := B22 a b
  A' := A22 (a + b) (-b)
  B' := B22 (a + b) (-b)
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
    have prod : IDv (p : Int) ((a * y - 2 * (b * x)) * ((a + b) * y - 2 * (-b * x))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(2 * (b * b)))) (by rw [← hp]; unfold f1 f2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (2 * b * ((a + b) * x + 2 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(a + b))) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b) * x + 2 * (b * y)) && dB p (a * y - 2 * (b * x))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (2 * b * ((a + b + -b) * x + 2 * (-b * y))) :=
        idv_eq (idv_lin h' (idv_self (p : Int)) a (-y)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b + -b) * x + 2 * (-b * y)) && dB p ((a + b) * y - 2 * (-b * x))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd hp hp1 hP h3 h5
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B22; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B22; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + 2 * (b * y)) && dB p (a * y - 2 * (b * x))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (2 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-(2 * b))) (by lib_int))]; rfl
    · show (dB p ((a + b + -b) * x + 2 * (-b * y)) && dB p ((a + b) * y - 2 * (-b * x))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(2 * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (a + b) (2 * b)) (by lib_int))]; rfl

include hp hp1 hP h2 h3 h5 in
/-- **f₁-prime relations.** p = f₁(a, b), p ∤ 30: r_i(pn) + [p ∣ n] r_i(n/p) = 2 r_i(n) for both forms. -/
theorem relA (n : Nat) : RF f1 (p * n) + Cn (pairA11 hp hp1 hP h3 h5) n = RF f1 n + RF f1 n
    ∧ RF f2 (p * n) + Cn (pairA22 hp hp1 hP h2 h3 h5) n = RF f2 n + RF f2 n :=
  ⟨rel _ n, rel _ n⟩

end

end LibPair15A

#print axioms LibPair15A.f1_bound
#print axioms LibPair15A.f2_bound
#print axioms LibPair15A.s_ndvd
#print axioms LibPair15A.pairA11
#print axioms LibPair15A.pairA22
#print axioms LibPair15A.relA

#print axioms LibPair15A.key
#print axioms LibPair15A.f1_s
#print axioms LibPair15A.f2_s
#print axioms LibPair15A.b_ndvd
#print axioms LibPair15A.two_ndvd
#print axioms LibPair15A.dB_t
