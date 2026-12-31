/-
  lib/Pair20B.lean — T46 shared library (G1547d4, discriminant −20): the two-form packages at a prime p = f₂(a, b)
  (ρ = (2a + b) + b√−5 in the non-principal class, N ρ = 2p), p ∤ 10; conjugate point (a + b, −b).

    b_ndvd2, c_ndvd2   p ∤ b,  p ∤ 2a + b
    pairB12            FPair f₁ f₂ p   (A = comp22c(a, b, ·) : f₂ → f₁,  B = comp12c(·, a, b) : f₁ → f₂)
    pairB21            FPair f₂ f₁ p   (A = comp12(·, a, b) : f₁ → f₂,  B = comp22c(·, a, b) : f₂ → f₁)
    relB               r₁(pn) + C = 2 r₂(n),  r₂(pn) + C′ = 2 r₁(n)
  Cover identities (work/certs/g1547): F = f₁: b₂b₂′ = 2y²p − b²F, b·b₁ = yp + a·b₂;  F = f₂: 2b₂b₂′ = y²p − b²F, b·b₁ = yp − (2a+b)b₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair20A

namespace LibPair20B
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp20 LibFormCount LibFormRel LibPair20A

section
variable {a b : Int} {p : Nat} (hp : f2 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (h5 : ¬ p ∣ 5)

include hp hp1 hP h2 in
theorem b_ndvd2 : ¬ IDv (p : Int) b := fun hb => by
  have h2a : IDv (p : Int) (2 * (a * a)) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(2 * a + 3 * b))) (by rw [← hp]; unfold f2; lib_int)
  have ha : IDv (p : Int) a := by
    cases euclid_int hP h2a with
    | inl h => exact absurd (idv_natAbs h) h2
    | inr h => exact (euclid_int hP h).elim id id
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f2 a' b') := by
    rw [show (p : Int) * ((p : Int) * f2 a' b') = f2 ((p : Int) * a') ((p : Int) * b') by rw [f2_s]; lib_int, ← ha', ← hb', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP h2 h5 in
theorem c_ndvd2 : ¬ IDv (p : Int) (2 * a + b) := fun hc => by
  have h5b : IDv (p : Int) (5 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) hc 2 (-(2 * a + b))) (by rw [← hp]; unfold f2; lib_int)
  cases euclid_int hP h5b with
  | inl h => exact h5 (idv_natAbs h)
  | inr h => exact b_ndvd2 hp hp1 hP h2 ((euclid_int hP h).elim id id)

theorem f2_conj (a b : Int) : f2 (a + b) (-b) = f2 a b := by unfold f2; lib_int

/-- comp22c(a, b, u, v) : f₂ → f₁ -/
def AB12 (a b : Int) (u v : Int) : Int × Int := (2 * (a * u) + a * v + b * u + 3 * (b * v), b * u - a * v)
/-- comp12c(x, y, a, b) : f₁ → f₂ -/
def BB12 (a b : Int) (x y : Int) : Int × Int := (x * a + y * a + 3 * (y * b), x * b - 2 * (y * a) - y * b)

include hp hp1 hP h2 h5 in
def pairB12 : FPair f1 f2 p where
  A := AB12 a b
  B := BB12 a b
  A' := AB12 (a + b) (-b)
  B' := BB12 (a + b) (-b)
  hp1 := hp1
  hP := hP
  hFb := f1_bound
  hGb := f2_bound
  hFs := f1_s
  hGs := f2_s
  hFA := fun x y => by unfold AB12; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold BB12; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1 := fun k u v => by unfold AB12; dsimp only; lib_int
  hA2 := fun k u v => by unfold AB12; dsimp only; lib_int
  hFA' := fun x y => by unfold AB12; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold BB12; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1' := fun k u v => by unfold AB12; dsimp only; lib_int
  hA2' := fun k u v => by unfold AB12; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd2 hp hp1 hP h2
    have prod : IDv (p : Int) ((x * b - 2 * (y * a) - y * b) * (x * -b - 2 * (y * (a + b)) - y * -b)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (2 * (y * y)) (-(b * b))) (by rw [← hp]; unfold f1 f2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (x * a + y * a + 3 * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y a) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + y * a + 3 * (y * b)) && dB p (x * b - 2 * (y * a) - y * b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (x * (a + b) + y * (a + b) + 3 * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) (-(a + b))) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * (a + b) + y * (a + b) + 3 * (y * -b)) && dB p (x * -b - 2 * (y * (a + b)) - y * -b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hb := b_ndvd2 hp hp1 hP h2
    have hc := c_ndvd2 hp hp1 hP h2 h5
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d2 := dB_true u2; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * b * x) := idv_eq (idv_lin d2 d4 1 (-1)) (by unfold BB12; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * (2 * a + b) * y) := idv_eq (idv_lin d2 d4 (-1) (-1)) (by unfold BB12; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left (two_ndvd hP h2 hb), (euclid_int hP hy).resolve_left (two_ndvd hP h2 hc)⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (x * a + y * a + 3 * (y * b)) && dB p (x * b - 2 * (y * a) - y * b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (a + 3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hx hy b (-(2 * a + b))) (by lib_int))]; rfl
    · show (dB p (x * (a + b) + y * (a + b) + 3 * (y * -b)) && dB p (x * -b - 2 * (y * (a + b)) - y * -b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (a + b - 3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hx hy (-b) (-(2 * (a + b)) + b)) (by lib_int))]; rfl

/-- comp12(x, y, a, b) : f₁ → f₂ -/
def AB21 (a b : Int) (x y : Int) : Int × Int := (x * a - y * a - 3 * (y * b), x * b + 2 * (y * a) + y * b)
/-- comp22c(u, v, a, b) : f₂ → f₁ -/
def BB21 (a b : Int) (u v : Int) : Int × Int := (2 * (u * a) + u * b + v * a + 3 * (v * b), v * a - u * b)

include hp hp1 hP h2 h5 in
def pairB21 : FPair f2 f1 p where
  A := AB21 a b
  B := BB21 a b
  A' := AB21 (a + b) (-b)
  B' := BB21 (a + b) (-b)
  hp1 := hp1
  hP := hP
  hFb := f2_bound
  hGb := f1_bound
  hFs := f2_s
  hGs := f1_s
  hFA := fun x y => by unfold AB21; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB := fun x y => by unfold BB21; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1 := fun k u v => by unfold AB21; dsimp only; lib_int
  hA2 := fun k u v => by unfold AB21; dsimp only; lib_int
  hFA' := fun x y => by unfold AB21; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hGB' := fun x y => by unfold BB21; dsimp only; rw [← hp]; unfold f1 f2; lib_int
  hBA1' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hBA2' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB1' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hAB2' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold f2; lib_int
  hA1' := fun k u v => by unfold AB21; dsimp only; lib_int
  hA2' := fun k u v => by unfold AB21; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd2 hp hp1 hP h2
    have prod2 : IDv (p : Int) (2 * ((y * a - x * b) * (y * (a + b) - x * -b))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold f2; lib_int)
    have prod : IDv (p : Int) ((y * a - x * b) * (y * (a + b) - x * -b)) := by
      cases euclid_int hP prod2 with
      | inl h => exact absurd (idv_natAbs h) h2
      | inr h => exact h
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (2 * (x * a) + x * b + y * a + 3 * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(2 * a + b))) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (2 * (x * a) + x * b + y * a + 3 * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (2 * (x * (a + b)) + x * -b + y * (a + b) + 3 * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) (2 * a + b)) (by rw [← hp]; unfold f2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (2 * (x * (a + b)) + x * -b + y * (a + b) + 3 * (y * -b)) && dB p (y * (a + b) - x * -b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hb := b_ndvd2 hp hp1 hP h2
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1
    have h5y : IDv (p : Int) (5 * (b * y)) := idv_eq (idv_lin d1 d3 1 (-1)) (by unfold BB21; dsimp only; lib_int)
    have hby : IDv (p : Int) (b * y) := by
      cases euclid_int hP h5y with
      | inl h => exact absurd (idv_natAbs h) h5
      | inr h => exact h
    have hy := (euclid_int hP hby).resolve_left hb
    have hbx : IDv (p : Int) (b * x) := idv_eq (idv_lin hy d2 a (-1)) (by unfold BB21; dsimp only; lib_int)
    exact ⟨(euclid_int hP hbx).resolve_left hb, hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (2 * (x * a) + x * b + y * a + 3 * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a + b) (a + 3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (2 * (x * (a + b)) + x * -b + y * (a + b) + 3 * (y * -b)) && dB p (y * (a + b) - x * -b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * (a + b) - b) (a + b - 3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (a + b) b) (by lib_int))]; rfl

include hp hp1 hP h2 h5 in
/-- **f₂-prime relations.** p = f₂(a, b), p ∤ 10: r₁(pn) + C = 2r₂(n), r₂(pn) + C′ = 2r₁(n). -/
theorem relB (n : Nat) : RF f1 (p * n) + Cn (pairB12 hp hp1 hP h2 h5) n = RF f2 n + RF f2 n
    ∧ RF f2 (p * n) + Cn (pairB21 hp hp1 hP h2 h5) n = RF f1 n + RF f1 n :=
  ⟨rel _ n, rel _ n⟩

end

end LibPair20B

#print axioms LibPair20B.pairB12
#print axioms LibPair20B.pairB21
#print axioms LibPair20B.relB

#print axioms LibPair20B.b_ndvd2
#print axioms LibPair20B.c_ndvd2
#print axioms LibPair20B.f2_conj
