/-
  lib/Pair31B.lean — T46 shared library (G1583c, discriminant −31): the packages at a prime p = f₁(a, b) of the
  non-principal class, p ≠ 2, 31 (Pair23B with c = 8; 𝔞³ = (ω), so M = β̄γ′ω/4 = (2bx + (2a+b)y, ax − 2by), M∘M = p).

    pair01   FPair f₀ f₁ p        trip   FTri f₁ f₀ f₁ p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair31A

namespace LibPair31B
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibPair31A

def A01 (a b : Int) (x y : Int) : Int × Int := (2 * (a * x) + b * x + 4 * (b * y), a * y - b * x)
def B01 (a b : Int) (x y : Int) : Int × Int := (a * x - 4 * (b * y), b * x + b * y + 2 * (a * y))
def A01' (a b : Int) (x y : Int) : Int × Int := (2 * (a * x) + a * y + 4 * (b * y), b * x - a * y)
def B01' (a b : Int) (x y : Int) : Int × Int := (a * x + a * y + 4 * (b * y), b * x - 2 * (a * y))
def M (a b : Int) (x y : Int) : Int × Int := (2 * (b * x) + (2 * a + b) * y, a * x - 2 * (b * y))

section
variable {a b : Int} {p : Nat} (hp : f1 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ IDv (p : Int) 2) (h31 : ¬ IDv (p : Int) 31)

include hp hp1 in
theorem ab_both : IDv (p : Int) a → IDv (p : Int) b → False := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f1 u v) := by
    rw [show (p : Int) * ((p : Int) * f1 u v) = f1 ((p : Int) * u) ((p : Int) * v) by rw [f1_s]; lib_int, ← hu, ← hv, hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have := LibGcd.dvd_one' (idv_natAbs ⟨_, e2⟩)
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

theorem two_of4 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h : IDv (p : Int) 4) : IDv (p : Int) 2 :=
  (euclid_int hP (show IDv (p : Int) (2 * 2) from h)).elim id id

include hp hp1 hP h2 in
theorem a_ndvd1 : ¬ IDv (p : Int) a := fun ha => by
  have h4 : IDv (p : Int) (4 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(2 * a + b))) (by rw [← hp]; unfold f1; lib_int)
  cases euclid_int hP h4 with
  | inl h => exact h2 (two_of4 hP h)
  | inr h => exact ab_both hp hp1 ha ((euclid_int hP h).elim id id)

include hp hp1 hP h2 in
theorem b_ndvd1 : ¬ IDv (p : Int) b := fun hb => by
  have h2a : IDv (p : Int) (2 * (a * a)) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(a + 4 * b))) (by rw [← hp]; unfold f1; lib_int)
  cases euclid_int hP h2a with
  | inl h => exact h2 h
  | inr h => exact a_ndvd1 hp hp1 hP h2 ((euclid_int hP h).elim id id)

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

include hp hp1 hP h2 h31 in
theorem from31a {z : Int} (h : IDv (p : Int) (31 * a * z)) : IDv (p : Int) z := by
  cases euclid_int hP h with
  | inl h' =>
    cases euclid_int hP h' with
    | inl h'' => exact absurd h'' h31
    | inr h'' => exact absurd h'' (a_ndvd1 hp hp1 hP h2)
  | inr h' => exact h'

include hp hp1 hP h2 h31 in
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
    have ha := a_ndvd1 hp hp1 hP h2
    have hb := b_ndvd1 hp hp1 hP h2
    have prod : IDv (p : Int) ((a * x - 4 * (b * y)) * (b * x - 2 * (a * y))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (-(x * y)) (a * b)) (by rw [← hp]; unfold f0 f1; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (b * x + b * y + 2 * (a * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - 4 * (b * y)) && dB p (b * x + b * y + 2 * (a * y))) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + a * y + 4 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y a) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + a * y + 4 * (b * y)) && dB p (b * x - 2 * (a * y))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (31 * a * x) :=
      idv_eq (idv_lin (idv_lin d1 d2 15 (-4)) (idv_lin d3 d4 16 4) 1 1) (by unfold B01 B01'; dsimp only; lib_int)
    have hy : IDv (p : Int) (31 * a * y) :=
      idv_eq (idv_lin (idv_lin d1 d2 1 8) (idv_lin d3 d4 (-1) (-8)) 1 1) (by unfold B01 B01'; dsimp only; lib_int)
    exact ⟨from31a hp hp1 hP h2 h31 hx, from31a hp hp1 hP h2 h31 hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x - 4 * (b * y)) && dB p (b * x + b * y + 2 * (a * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(4 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy b (b + 2 * a)) (by lib_int))]; rfl
    · show (dB p (a * x + a * y + 4 * (b * y)) && dB p (b * x - 2 * (a * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (a + 4 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy b (-(2 * a))) (by lib_int))]; rfl

include hp hp1 hP h2 h31 in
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
    have ha := a_ndvd1 hp hp1 hP h2
    have prod : IDv (p : Int) (2 * ((a * y - b * x) * (a * x - 2 * (b * y)))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * y) (-(a * b))) (by rw [← hp]; unfold f1; lib_int)
    have prod' : IDv (p : Int) ((a * y - b * x) * (a * x - 2 * (b * y))) := by
      cases euclid_int hP prod with
      | inl h => exact absurd h h2
      | inr h => exact h
    cases euclid_int hP prod' with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (2 * (a * x) + b * x + 4 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (4 * b)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (2 * (a * x) + b * x + 4 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (a * (2 * (b * x) + (2 * a + b) * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (2 * b)) (by rw [← hp]; unfold f1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (2 * (b * x) + (2 * a + b) * y) && dB p (a * x - 2 * (b * y))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (31 * a * x) :=
      idv_eq (idv_lin (idv_lin d1 d2 8 4) (idv_lin d3 d4 (-2) 15) 1 1) (by unfold A01 M; dsimp only; lib_int)
    have hy : IDv (p : Int) (31 * a * y) :=
      idv_eq (idv_lin (idv_lin d1 d2 (-1) 15) (idv_lin d3 d4 8 2) 1 1) (by unfold A01 M; dsimp only; lib_int)
    exact ⟨from31a hp hp1 hP h2 h31 hx, from31a hp hp1 hP h2 h31 hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (2 * (a * x) + b * x + 4 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a + b) (4 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy (-b) a) (by lib_int))]; rfl
    · show (dB p (2 * (b * x) + (2 * a + b) * y) && dB p (a * x - 2 * (b * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * b) (2 * a + b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy a (-(2 * b))) (by lib_int))]; rfl

end

end LibPair31B

#print axioms LibPair31B.a_ndvd1
#print axioms LibPair31B.b_ndvd1
#print axioms LibPair31B.pair01
#print axioms LibPair31B.trip

#print axioms LibPair31B.ab_both
#print axioms LibPair31B.two_of4
#print axioms LibPair31B.dB_t
#print axioms LibPair31B.from31a
