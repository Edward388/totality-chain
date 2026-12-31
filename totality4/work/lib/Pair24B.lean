/-
  lib/Pair24B.lean — T46 shared library (G1552d, discriminant −24): the two-form packages at a prime p = g₂(a, b)
  (ρ = 2a + b√−6 ∈ I = (2, √−6), N ρ = 2p), p ∤ 6; conjugate point (a, −b).

    b_ndvd2            p ∤ b
    pairB12            FPair g₁ g₂ p   (A = ρ·/2 = comp22(a, b, ·) : g₂ → g₁,  B = ρ̄· : g₁ → g₂)
    pairB21            FPair g₂ g₁ p   (A = ρ· : g₁ → g₂,  B = ρ̄·/2 : g₂ → g₁)
    relB               r₁(pn) + C = 2 r₂(n),  r₂(pn) + C′ = 2 r₁(n)
  Cover identities: F = g₁: B₂B₂′ = 2y²p − b²F, b·B₁ = yp − a·B₂;  F = g₂: 2B₂B₂′ = y²p − b²F, b·B₁ = yp − 2a·B₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair24A

namespace LibPair24B
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp24 LibFormCount LibFormRel LibPair24A

section
variable {a b : Int} {p : Nat} (hp : g2 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3)

include hp hp1 hP h2 in
theorem b_ndvd2 : ¬ IDv (p : Int) b := fun hb => by
  have h2a : IDv (p : Int) (2 * (a * a)) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(3 * b))) (by rw [← hp]; unfold g2; lib_int)
  have ha : IDv (p : Int) a := by
    cases euclid_int hP h2a with
    | inl h => exact absurd (idv_natAbs h) h2
    | inr h => exact (euclid_int hP h).elim id id
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * g2 a' b') := by
    rw [show (p : Int) * ((p : Int) * g2 a' b') = g2 ((p : Int) * a') ((p : Int) * b') by rw [g2_s]; lib_int, ← ha', ← hb', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hP h2 in
theorem of_two {z : Int} (h : IDv (p : Int) (2 * z)) : IDv (p : Int) z :=
  (euclid_int hP h).resolve_left (fun h' => h2 (idv_natAbs h'))

include hP h2 h3 in
theorem of_six {z : Int} (h : IDv (p : Int) (6 * z)) : IDv (p : Int) z := by
  have h' : IDv (p : Int) (2 * (3 * z)) := idv_eq h (by lib_int)
  exact (euclid_int hP (of_two hP h2 h')).resolve_left (fun h'' => h3 (idv_natAbs h''))

/-- comp22(a, b, u, v) : g₂ → g₁ -/
def AB12 (a b : Int) (u v : Int) : Int × Int := (2 * (a * u) - 3 * (b * v), a * v + b * u)
/-- ρ̄ · (x + y√−6) = 2U + V√−6 : g₁ → g₂ -/
def BB12 (a b : Int) (x y : Int) : Int × Int := (a * x + 3 * (b * y), 2 * (a * y) - b * x)

include hp hp1 hP h2 h3 in
def pairB12 : FPair g1 g2 p where
  A := AB12 a b
  B := BB12 a b
  A' := AB12 a (-b)
  B' := BB12 a (-b)
  hp1 := hp1
  hP := hP
  hFb := g1_bound
  hGb := g2_bound
  hFs := g1_s
  hGs := g2_s
  hFA := fun x y => by unfold AB12; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hGB := fun x y => by unfold BB12; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hBA1 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hBA2 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB1 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB2 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hA1 := fun k u v => by unfold AB12; dsimp only; lib_int
  hA2 := fun k u v => by unfold AB12; dsimp only; lib_int
  hFA' := fun x y => by unfold AB12; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hGB' := fun x y => by unfold BB12; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hBA1' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hBA2' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB1' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB2' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold g2; lib_int
  hA1' := fun k u v => by unfold AB12; dsimp only; lib_int
  hA2' := fun k u v => by unfold AB12; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd2 hp hp1 hP h2
    have prod : IDv (p : Int) ((2 * (a * y) - b * x) * (2 * (a * y) - -b * x)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (2 * (y * y)) (-(b * b))) (by rw [← hp]; unfold g1 g2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (a * x + 3 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold g2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + 3 * (b * y)) && dB p (2 * (a * y) - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + 3 * (-b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold g2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + 3 * (-b * y)) && dB p (2 * (a * y) - -b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hb := b_ndvd2 hp hp1 hP h2
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * (b * x)) := idv_eq (idv_lin d4 d2 1 (-1)) (by unfold BB12; dsimp only; lib_int)
    have hy : IDv (p : Int) (6 * (b * y)) := idv_eq (idv_lin d1 d3 1 (-1)) (by unfold BB12; dsimp only; lib_int)
    exact ⟨(euclid_int hP (of_two hP h2 hx)).resolve_left hb, (euclid_int hP (of_six hP h2 h3 hy)).resolve_left hb⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x + 3 * (b * y)) && dB p (2 * (a * y) - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (2 * a) (-b)) (by lib_int))]; rfl
    · show (dB p (a * x + 3 * (-b * y)) && dB p (2 * (a * y) - -b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(3 * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (2 * a) b) (by lib_int))]; rfl

/-- ρ · (x + y√−6) = 2U + V√−6 : g₁ → g₂ -/
def AB21 (a b : Int) (x y : Int) : Int × Int := (a * x - 3 * (b * y), 2 * (a * y) + b * x)
/-- ρ̄ · (2u + v√−6) / 2 : g₂ → g₁ -/
def BB21 (a b : Int) (u v : Int) : Int × Int := (2 * (a * u) + 3 * (b * v), a * v - b * u)

include hp hp1 hP h2 h3 in
def pairB21 : FPair g2 g1 p where
  A := AB21 a b
  B := BB21 a b
  A' := AB21 a (-b)
  B' := BB21 a (-b)
  hp1 := hp1
  hP := hP
  hFb := g2_bound
  hGb := g1_bound
  hFs := g2_s
  hGs := g1_s
  hFA := fun x y => by unfold AB21; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hGB := fun x y => by unfold BB21; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hBA1 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hBA2 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB1 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB2 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hA1 := fun k u v => by unfold AB21; dsimp only; lib_int
  hA2 := fun k u v => by unfold AB21; dsimp only; lib_int
  hFA' := fun x y => by unfold AB21; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hGB' := fun x y => by unfold BB21; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hBA1' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hBA2' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB1' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hAB2' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold g2; lib_int
  hA1' := fun k u v => by unfold AB21; dsimp only; lib_int
  hA2' := fun k u v => by unfold AB21; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd2 hp hp1 hP h2
    have prod2 : IDv (p : Int) (2 * ((a * y - b * x) * (a * y - -b * x))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold g2; lib_int)
    have prod := of_two hP h2 prod2
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (2 * (a * x) + 3 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(2 * a))) (by rw [← hp]; unfold g2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (2 * (a * x) + 3 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (2 * (a * x) + 3 * (-b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) (2 * a)) (by rw [← hp]; unfold g2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (2 * (a * x) + 3 * (-b * y)) && dB p (a * y - -b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hb := b_ndvd2 hp hp1 hP h2
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * (b * x)) := idv_eq (idv_lin d4 d2 1 (-1)) (by unfold BB21; dsimp only; lib_int)
    have hy : IDv (p : Int) (6 * (b * y)) := idv_eq (idv_lin d1 d3 1 (-1)) (by unfold BB21; dsimp only; lib_int)
    exact ⟨(euclid_int hP (of_two hP h2 hx)).resolve_left hb, (euclid_int hP (of_six hP h2 h3 hy)).resolve_left hb⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (2 * (a * x) + 3 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a) (3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (2 * (a * x) + 3 * (-b * y)) && dB p (a * y - -b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a) (-(3 * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a b) (by lib_int))]; rfl

include hp hp1 hP h2 h3 in
/-- **g₂-prime relations.** p = g₂(a, b), p ∤ 6: r₁(pn) + C = 2r₂(n), r₂(pn) + C′ = 2r₁(n). -/
theorem relB (n : Nat) : RF g1 (p * n) + Cn (pairB12 hp hp1 hP h2 h3) n = RF g2 n + RF g2 n
    ∧ RF g2 (p * n) + Cn (pairB21 hp hp1 hP h2 h3) n = RF g1 n + RF g1 n :=
  ⟨rel _ n, rel _ n⟩

end

end LibPair24B

#print axioms LibPair24B.pairB12
#print axioms LibPair24B.pairB21
#print axioms LibPair24B.relB

#print axioms LibPair24B.b_ndvd2
#print axioms LibPair24B.of_two
#print axioms LibPair24B.of_six
