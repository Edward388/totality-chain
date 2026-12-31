/-
  lib/Pair23B.lean — T46 shared library (G1577c, discriminant −23): the packages at a prime p = f₁(a, b) of the
  non-principal class (β = 2a + bω ∈ 𝔞 = (2, ω), N β = 2p), p ∤ 6, p ≠ 23:

    A01, B01      f₁ → f₀ (β̄γ/2) and f₀ → f₁ (βδ in the basis (2, ω) of 𝔞)
    A01', B01'    the conjugate pair through 𝔞̄ (basis (2, ω̄), whose norm form is again f₁)
    M             f₁ → f₁ through 𝔞̄ → 𝔞:  β̄γ′μ/4 with μ = 2 − ω (𝔞³ = (μ)), M∘M = p
    pair01        FPair f₀ f₁ p          (r₀(pn) = 2r₁(n), p ∤ n)
    trip          FTri f₁ f₀ f₁ p        (r₁(pn) = r₀(n) + r₁(n), p ∤ n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair23A

namespace LibPair23B
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibSplit23 LibPair23A

def A01 (a b : Int) (x y : Int) : Int × Int := (2 * (a * x) + b * x + 3 * (b * y), a * y - b * x)
def B01 (a b : Int) (x y : Int) : Int × Int := (a * x - 3 * (b * y), b * x + b * y + 2 * (a * y))
def A01' (a b : Int) (x y : Int) : Int × Int := (2 * (a * x) + a * y + 3 * (b * y), b * x - a * y)
def B01' (a b : Int) (x y : Int) : Int × Int := (a * x + a * y + 3 * (b * y), b * x - 2 * (a * y))
def M (a b : Int) (x y : Int) : Int × Int := ((a - b) * x - (a + 2 * b) * y, -((a + b) * x) + (b - a) * y)

section
variable {a b : Int} {p : Nat} (hp : f1 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h6 : ¬ IDv (p : Int) 6) (h23 : ¬ IDv (p : Int) 23)

include hp hp1 in
theorem ab_both : IDv (p : Int) a → IDv (p : Int) b → False := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f1 u v) := by
    rw [show (p : Int) * ((p : Int) * f1 u v) = f1 ((p : Int) * u) ((p : Int) * v) by rw [f1_s]; lib_int, ← hu, ← hv, hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have := LibGcd.dvd_one' (idv_natAbs ⟨_, e2⟩)
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

theorem six_of2 {p : Nat} (h : IDv (p : Int) 2) : IDv (p : Int) 6 := idv_eq (idv_mul_l 3 h) (by lib_int)
theorem six_of3 {p : Nat} (h : IDv (p : Int) 3) : IDv (p : Int) 6 := idv_eq (idv_mul_l 2 h) (by lib_int)

include hp hp1 hP h6 in
theorem a_ndvd1 : ¬ IDv (p : Int) a := fun ha => by
  have h3 : IDv (p : Int) (3 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(2 * a + b))) (by rw [← hp]; unfold f1; lib_int)
  cases euclid_int hP h3 with
  | inl h => exact h6 (six_of3 h)
  | inr h => exact ab_both hp hp1 ha ((euclid_int hP h).elim id id)

include hp hp1 hP h6 in
theorem apb_ndvd : ¬ IDv (p : Int) (a + b) := fun hs => by
  have h4 : IDv (p : Int) (2 * (2 * (b * b))) := idv_eq (idv_lin (idv_self (p : Int)) hs 1 (-(2 * a - b))) (by rw [← hp]; unfold f1; lib_int)
  cases euclid_int hP h4 with
  | inl h => exact h6 (six_of2 h)
  | inr h =>
    cases euclid_int hP h with
    | inl h' => exact h6 (six_of2 h')
    | inr h' =>
      have hb := (euclid_int hP h').elim id id
      exact ab_both hp hp1 (idv_eq (idv_lin hs hb 1 (-1)) (by lib_int)) hb

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

include hp hp1 hP h6 h23 in
theorem from23a {z : Int} (h : IDv (p : Int) (23 * a * z)) : IDv (p : Int) z := by
  cases euclid_int hP h with
  | inl h' =>
    cases euclid_int hP h' with
    | inl h'' => exact absurd h'' h23
    | inr h'' => exact absurd h'' (a_ndvd1 hp hp1 hP h6)
  | inr h' => exact h'

include hp hp1 hP h6 h23 in
/-- **Non-principal prime, f₀ ↔ f₁.** -/
def pair01 : FPair f0 f1 p where
  A := A01 a b
  B := B01 a b
  A' := A01' a b
  B' := B01' a b
  hp1 := hp1
  hP := hP
  hFb := f0_bound
  hGb := f1_bound
  hFs := f0_s
  hGs := f1_s
  hFA := fun x y => by unfold A01; dsimp only; rw [← hp]; unfold f0 f1; lib_int
  hGB := fun x y => by unfold B01; dsimp only; rw [← hp]; unfold f0 f1; lib_int
  hBA1 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1 := fun k u v => by unfold A01; dsimp only; lib_int
  hA2 := fun k u v => by unfold A01; dsimp only; lib_int
  hFA' := fun x y => by unfold A01'; dsimp only; rw [← hp]; unfold f0 f1; lib_int
  hGB' := fun x y => by unfold B01'; dsimp only; rw [← hp]; unfold f0 f1; lib_int
  hBA1' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1' := fun k u v => by unfold A01'; dsimp only; lib_int
  hA2' := fun k u v => by unfold A01'; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd1 hp hp1 hP h6
    have hb : ¬ IDv (p : Int) b := fun hb => by
      have h2 : IDv (p : Int) (2 * (a * a)) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(a + 3 * b))) (by rw [← hp]; unfold f1; lib_int)
      cases euclid_int hP h2 with
      | inl h => exact h6 (six_of2 h)
      | inr h => exact ha ((euclid_int hP h).elim id id)
    have prod : IDv (p : Int) ((a * x - 3 * (b * y)) * (b * x - 2 * (a * y))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (-(x * y)) (a * b)) (by rw [← hp]; unfold f0 f1; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (b * x + b * y + 2 * (a * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - 3 * (b * y)) && dB p (b * x + b * y + 2 * (a * y))) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + a * y + 3 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y a) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + a * y + 3 * (b * y)) && dB p (b * x - 2 * (a * y))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (23 * a * x) :=
      idv_eq (idv_lin (idv_lin d1 d2 11 (-3)) (idv_lin d3 d4 12 3) 1 1) (by unfold B01 B01'; dsimp only; lib_int)
    have hy : IDv (p : Int) (23 * a * y) :=
      idv_eq (idv_lin (idv_lin d1 d2 1 6) (idv_lin d3 d4 (-1) (-6)) 1 1) (by unfold B01 B01'; dsimp only; lib_int)
    exact ⟨from23a hp hp1 hP h6 h23 hx, from23a hp hp1 hP h6 h23 hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x - 3 * (b * y)) && dB p (b * x + b * y + 2 * (a * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(3 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy b (b + 2 * a)) (by lib_int))]; rfl
    · show (dB p (a * x + a * y + 3 * (b * y)) && dB p (b * x - 2 * (a * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (a + 3 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy b (-(2 * a))) (by lib_int))]; rfl

include hp hp1 hP h6 h23 in
/-- **Non-principal prime, f₁ → (f₀, f₁).** -/
def trip : FTri f1 f0 f1 p where
  A := B01 a b
  B := A01 a b
  A' := M a b
  B' := M a b
  hp1 := hp1
  hP := hP
  hFb := f1_bound
  hGb := f0_bound
  hFs := f1_s
  hGs := f0_s
  hHb := f1_bound
  hHs := f1_s
  hFA := fun x y => by unfold B01; dsimp only; rw [← hp]; unfold f0 f1; lib_int
  hGB := fun x y => by unfold A01; dsimp only; rw [← hp]; unfold f0 f1; lib_int
  hBA1 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1 := fun k u v => by unfold B01; dsimp only; lib_int
  hA2 := fun k u v => by unfold B01; dsimp only; lib_int
  hFA' := fun x y => by unfold M; dsimp only; rw [← hp]; unfold f1; lib_int
  hGB' := fun x y => by unfold M; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA1' := fun x y => by unfold M; dsimp only; rw [← hp]; unfold f1; lib_int
  hBA2' := fun x y => by unfold M; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB1' := fun x y => by unfold M; dsimp only; rw [← hp]; unfold f1; lib_int
  hAB2' := fun x y => by unfold M; dsimp only; rw [← hp]; unfold f1; lib_int
  hA1' := fun k u v => by unfold M; dsimp only; lib_int
  hA2' := fun k u v => by unfold M; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd1 hp hp1 hP h6
    have hab := apb_ndvd hp hp1 hP h6
    have prod : IDv (p : Int) (3 * ((a * y - b * x) * (-((a + b) * x) + (b - a) * y))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * x - x * y) (-(a * a - a * b))) (by rw [← hp]; unfold f1; lib_int)
    have prod' : IDv (p : Int) ((a * y - b * x) * (-((a + b) * x) + (b - a) * y)) := by
      cases euclid_int hP prod with
      | inl h => exact absurd (six_of3 h) h6
      | inr h => exact h
    cases euclid_int hP prod' with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (2 * (a * x) + b * x + 3 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (3 * b)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (2 * (a * x) + b * x + 3 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) ((a + b) * ((a - b) * x - (a + 2 * b) * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) (b - a)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hab
      show (dB p ((a - b) * x - (a + 2 * b) * y) && dB p (-((a + b) * x) + (b - a) * y)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (23 * a * x) :=
      idv_eq (idv_lin (idv_lin d1 d2 6 3) (idv_lin d3 d4 7 (-4)) 1 1) (by unfold A01 M; dsimp only; lib_int)
    have hy : IDv (p : Int) (23 * a * y) :=
      idv_eq (idv_lin (idv_lin d1 d2 (-1) 11) (idv_lin d3 d4 (-5) (-7)) 1 1) (by unfold A01 M; dsimp only; lib_int)
    exact ⟨from23a hp hp1 hP h6 h23 hx, from23a hp hp1 hP h6 h23 hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (2 * (a * x) + b * x + 3 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a + b) (3 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy (-b) a) (by lib_int))]; rfl
    · show (dB p ((a - b) * x - (a + 2 * b) * y) && dB p (-((a + b) * x) + (b - a) * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a - b) (-(a + 2 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy (-(a + b)) (b - a)) (by lib_int))]; rfl

end

end LibPair23B

#print axioms LibPair23B.a_ndvd1
#print axioms LibPair23B.pair01
#print axioms LibPair23B.trip

#print axioms LibPair23B.ab_both
#print axioms LibPair23B.six_of2
#print axioms LibPair23B.six_of3
#print axioms LibPair23B.apb_ndvd
#print axioms LibPair23B.dB_t
#print axioms LibPair23B.from23a
