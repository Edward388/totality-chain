/-
  lib/Pair24A.lean — T46 shared library (G1552d, discriminant −24): the two-form packages at a prime p = g₁(a, b)
  (π = a + b√−6 principal), p ∤ 6.

    g1_bound, g2_bound   g(x, y) = m ⇒ |x|, |y| ≤ m
    b_ndvd, a_ndvd       p ∤ b,  p ∤ a
    pairA11              FPair g₁ g₁ p   (A = π·, B = π̄·;  conjugate pair (a, −b))
    pairA22              FPair g₂ g₂ p   (A = comp12(a, b, ·), B = comp12c(a, b, ·) on I = (2, √−6))
    relA                 r_i(pn) + C = 2 r_i(n) for both forms
  Cover identities: g₁: B₂B₂′ = y²p − b²F, b·B₁ = yp − a·B₂;  g₂: B₂B₂′ = y²p − 2b²F, 2b·B₁ = yp − a·B₂.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel
import lib.Root24

namespace LibPair24A
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp24 LibFormCount LibFormRel

theorem g1_bound (m : Nat) (x y : Int) (h : g1 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m :=
  LibNormP0B.N0_bound 5 m x y h

theorem g2_bound (m : Nat) (x y : Int) (h : g2 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : (m : Int) = ((2 * (x.natAbs * x.natAbs) + 3 * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show (m : Int) = 2 * ((x.natAbs * x.natAbs : Nat) : Int) + 3 * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; unfold g2; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨?_, ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (by decide))) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (by decide))) (Nat.le_add_left _ _)

theorem g1_s (k a b : Int) : g1 (k * a) (k * b) = k * k * g1 a b := by unfold g1; lib_int
theorem g2_s (k a b : Int) : g2 (k * a) (k * b) = k * k * g2 a b := by unfold g2; lib_int

section
variable {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3)

include hP h2 in
theorem two_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (2 * z) := fun h => by
  cases euclid_int hP h with
  | inl h' => exact h2 (idv_natAbs h')
  | inr h' => exact hz h'

include hP h3 in
theorem three_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (3 * z) := fun h => by
  cases euclid_int hP h with
  | inl h' => exact h3 (idv_natAbs h')
  | inr h' => exact hz h'

include hP h2 h3 in
theorem six_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (6 * z) := fun h =>
  two_ndvd hP h2 (three_ndvd hP h3 hz) (idv_eq h (by lib_int))
end

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

section
variable {a b : Int} {p : Nat} (hp : g1 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3)

include hp hp1 hP in
theorem b_ndvd : ¬ IDv (p : Int) b := LibNormP0C.v_ndvd (c' := 5) hp hp1 hP

include hp hp1 hP h2 h3 in
theorem a_ndvd : ¬ IDv (p : Int) a := fun ha => by
  have h6b : IDv (p : Int) (6 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-a)) (by rw [← hp]; unfold g1; lib_int)
  have hb := b_ndvd hp hp1 hP
  exact six_ndvd hP h2 h3 (fun hbb => hb ((euclid_int hP hbb).elim id id)) h6b

def A11 (a b : Int) (x y : Int) : Int × Int := (x * a - 6 * (y * b), x * b + y * a)
def B11 (a b : Int) (x y : Int) : Int × Int := (x * a + 6 * (y * b), y * a - x * b)

include hp hp1 hP h2 h3 in
def pairA11 : FPair g1 g1 p where
  A := A11 a b
  B := B11 a b
  A' := A11 a (-b)
  B' := B11 a (-b)
  hp1 := hp1
  hP := hP
  hFb := g1_bound
  hGb := g1_bound
  hFs := g1_s
  hGs := g1_s
  hFA := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold g1; lib_int
  hGB := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hBA1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hBA2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hA1 := fun k u v => by unfold A11; dsimp only; lib_int
  hA2 := fun k u v => by unfold A11; dsimp only; lib_int
  hFA' := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold g1; lib_int
  hGB' := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hBA1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hBA2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold g1; lib_int
  hA1' := fun k u v => by unfold A11; dsimp only; lib_int
  hA2' := fun k u v => by unfold A11; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((y * a - x * b) * (y * a - x * -b)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold g1; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (x * a + 6 * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold g1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 6 * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (x * a + 6 * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold g1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 6 * (y * -b)) && dB p (y * a - x * -b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have ha := a_ndvd hp hp1 hP h2 h3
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
    · show (dB p (x * a + 6 * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (6 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (x * a + 6 * (y * -b)) && dB p (y * a - x * -b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(6 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a b) (by lib_int))]; rfl

def A22 (a b : Int) (x y : Int) : Int × Int := (x * a - 3 * (y * b), y * a + 2 * (x * b))
def B22 (a b : Int) (x y : Int) : Int × Int := (x * a + 3 * (y * b), y * a - 2 * (x * b))

include hp hp1 hP h2 h3 in
def pairA22 : FPair g2 g2 p where
  A := A22 a b
  B := B22 a b
  A' := A22 a (-b)
  B' := B22 a (-b)
  hp1 := hp1
  hP := hP
  hFb := g2_bound
  hGb := g2_bound
  hFs := g2_s
  hGs := g2_s
  hFA := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hGB := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hBA1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hBA2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hA1 := fun k u v => by unfold A22; dsimp only; lib_int
  hA2 := fun k u v => by unfold A22; dsimp only; lib_int
  hFA' := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hGB' := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold g1 g2; lib_int
  hBA1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hBA2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hAB2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold g1; lib_int
  hA1' := fun k u v => by unfold A22; dsimp only; lib_int
  hA2' := fun k u v => by unfold A22; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := two_ndvd hP h2 (b_ndvd hp hp1 hP)
    have prod : IDv (p : Int) ((y * a - 2 * (x * b)) * (y * a - 2 * (x * -b))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(2 * (b * b)))) (by rw [← hp]; unfold g1 g2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (2 * b * (x * a + 3 * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold g1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 3 * (y * b)) && dB p (y * a - 2 * (x * b))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (2 * b * (x * a + 3 * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold g1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 3 * (y * -b)) && dB p (y * a - 2 * (x * -b))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have ha := a_ndvd hp hp1 hP h2 h3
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
    · show (dB p (x * a + 3 * (y * b)) && dB p (y * a - 2 * (x * b))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (3 * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-(2 * b))) (by lib_int))]; rfl
    · show (dB p (x * a + 3 * (y * -b)) && dB p (y * a - 2 * (x * -b))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(3 * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (2 * b)) (by lib_int))]; rfl

include hp hp1 hP h2 h3 in
/-- **g₁-prime relations.** p = g₁(a, b), p ∤ 6: r_i(pn) + [p ∣ n] r_i(n/p) = 2 r_i(n) for both forms. -/
theorem relA (n : Nat) : RF g1 (p * n) + Cn (pairA11 hp hp1 hP h2 h3) n = RF g1 n + RF g1 n
    ∧ RF g2 (p * n) + Cn (pairA22 hp hp1 hP h2 h3) n = RF g2 n + RF g2 n :=
  ⟨rel _ n, rel _ n⟩

end

end LibPair24A

#print axioms LibPair24A.g2_bound
#print axioms LibPair24A.pairA11
#print axioms LibPair24A.pairA22
#print axioms LibPair24A.relA

#print axioms LibPair24A.g1_bound
#print axioms LibPair24A.g1_s
#print axioms LibPair24A.g2_s
#print axioms LibPair24A.two_ndvd
#print axioms LibPair24A.three_ndvd
#print axioms LibPair24A.six_ndvd
#print axioms LibPair24A.dB_t
#print axioms LibPair24A.b_ndvd
#print axioms LibPair24A.a_ndvd
