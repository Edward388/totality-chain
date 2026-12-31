/-
  lib/PairQd.lean — T46 shared library (G1588a): the Hecke packages for the pair of forms
      f₀ = x² + xy + Qd·y²   (the principal form, ω² = ω − Qd)   and   f_Q = Qx² + xy + d·y²   (the class of 𝔞 = (Q, ω)),
  for all Q = qm + 1, d = dm + 1 at once (Pair23A/B, Pair31A/B are the cases (Q, d) = (2, 3), (2, 4)).

    pair00, pair11   p = f₀(a, b) principal, p ∤ Qd, p ∤ 4Qd − 1:   FPair f₀ f₀ p,  FPair f_Q f_Q p
    pair01           p = f_Q(a, b), p ∤ Q, p ∤ d, p ∤ 4Qd − 1:       FPair f₀ f_Q p
  (the maps: multiplication by π, π̄ on ℤ[ω] and on 𝔞 in the basis (Q, ω);  β = Qa + bω: β̄γ/Q, βδ and the 𝔞̄ pair.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel3
import lib.PairSymA

namespace LibPairQd
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel

def Qi (qm : Nat) : Int := ((qm + 1 : Nat) : Int)
def Di (dm : Nat) : Int := ((dm + 1 : Nat) : Int)

section
variable (qm dm : Nat)

def f0 (x y : Int) : Int := x * x + x * y + Qi qm * Di dm * (y * y)
def fQ (x y : Int) : Int := Qi qm * (x * x) + x * y + Di dm * (y * y)

theorem f0_s (k a b : Int) : f0 qm dm (k * a) (k * b) = k * k * f0 qm dm a b := by unfold f0; lib_int
theorem fQ_s (k a b : Int) : fQ qm dm (k * a) (k * b) = k * k * fQ qm dm a b := by unfold fQ; lib_int

theorem f0_bound (m : Nat) (x y : Int) (h : f0 qm dm x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = ((x.natAbs * x.natAbs + y.natAbs * y.natAbs + ((x + y).natAbs * (x + y).natAbs
      + 2 * ((qm * dm + qm + dm) * (y.natAbs * y.natAbs)))  : Nat) : Int) := by
    show 2 * (m : Int) = ((x.natAbs * x.natAbs : Nat) : Int) + ((y.natAbs * y.natAbs : Nat) : Int)
      + (((x + y).natAbs * (x + y).natAbs : Nat) + 2 * (((qm : Int) * (dm : Int) + (qm : Int) + (dm : Int)) * ((y.natAbs * y.natAbs : Nat) : Int)))
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f0 Qi Di
    rw [show ((qm + 1 : Nat) : Int) = (qm : Int) + 1 from rfl, show ((dm + 1 : Nat) : Int) = (dm : Int) + 1 from rfl]; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨LibPairSymA.key2 ?_, LibPairSymA.key2 ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem fQ_bound (m : Nat) (x y : Int) (h : fQ qm dm x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = (((2 * qm + 1) * (x.natAbs * x.natAbs) + (2 * dm + 1) * (y.natAbs * y.natAbs)
      + (x + y).natAbs * (x + y).natAbs : Nat) : Int) := by
    show 2 * (m : Int) = (2 * (qm : Int) + 1) * ((x.natAbs * x.natAbs : Nat) : Int) + (2 * (dm : Int) + 1) * ((y.natAbs * y.natAbs : Nat) : Int)
      + ((x + y).natAbs * (x + y).natAbs : Nat)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold fQ Qi Di
    rw [show ((qm + 1 : Nat) : Int) = (qm : Int) + 1 from rfl, show ((dm + 1 : Nat) : Int) = (dm : Int) + 1 from rfl]; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨LibPairSymA.key2 ?_, LibPairSymA.key2 ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

def P0 (a b : Int) (x y : Int) : Int × Int := (a * x - Qi qm * Di dm * (b * y), a * y + b * x + b * y)
def Q0 (a b : Int) (x y : Int) : Int × Int := ((a + b) * x + Qi qm * Di dm * (b * y), a * y - b * x)
def P1 (a b : Int) (x y : Int) : Int × Int := (a * x - Di dm * (b * y), a * y + Qi qm * (b * x) + b * y)
def Q1 (a b : Int) (x y : Int) : Int × Int := ((a + b) * x + Di dm * (b * y), a * y - Qi qm * (b * x))
def A01 (a b : Int) (x y : Int) : Int × Int := (Qi qm * (a * x) + b * x + Di dm * (b * y), a * y - b * x)
def B01 (a b : Int) (x y : Int) : Int × Int := (a * x - Di dm * (b * y), b * x + b * y + Qi qm * (a * y))
def A01' (a b : Int) (x y : Int) : Int × Int := (Qi qm * (a * x) + a * y + Di dm * (b * y), b * x - a * y)
def B01' (a b : Int) (x y : Int) : Int × Int := (a * x + a * y + Di dm * (b * y), b * x - Qi qm * (a * y))

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

/-! ### Principal primes -/

section Principal
variable {a b : Int} {p : Nat} (hp : f0 qm dm a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (hc : ¬ IDv (p : Int) (Qi qm * Di dm)) (hD : ¬ IDv (p : Int) (4 * (Qi qm * Di dm) - 1))

include hp hp1 in
theorem ab_both0 : IDv (p : Int) a → IDv (p : Int) b → False := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f0 qm dm u v) := by
    rw [show (p : Int) * ((p : Int) * f0 qm dm u v) = f0 qm dm ((p : Int) * u) ((p : Int) * v) by rw [f0_s]; lib_int, ← hu, ← hv, hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have := LibGcd.dvd_one' (idv_natAbs ⟨_, e2⟩)
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP in
theorem b_ndvd0 : ¬ IDv (p : Int) b := fun hb => by
  have ha2 : IDv (p : Int) (a * a) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(a + Qi qm * Di dm * b))) (by rw [← hp]; unfold f0; lib_int)
  exact ab_both0 qm dm hp hp1 ((euclid_int hP ha2).elim id id) hb

include hp hp1 hP hc in
theorem a_ndvd0 : ¬ IDv (p : Int) a := fun ha => by
  have h6 : IDv (p : Int) (Qi qm * Di dm * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(a + b))) (by rw [← hp]; unfold f0; lib_int)
  cases euclid_int hP h6 with
  | inl h => exact hc h
  | inr h => exact b_ndvd0 qm dm hp hp1 hP ((euclid_int hP h).elim id id)

include hp hp1 hP hD in
theorem s_ndvd0 : ¬ IDv (p : Int) (2 * a + b) := fun hs => by
  have h1 : IDv (p : Int) ((4 * (Qi qm * Di dm) - 1) * (b * b)) :=
    idv_eq (idv_lin (idv_self (p : Int)) (idv_mul_l (2 * a + b) hs) 4 (-1)) (by rw [← hp]; unfold f0; lib_int)
  cases euclid_int hP h1 with
  | inl h => exact hD h
  | inr h => exact b_ndvd0 qm dm hp hp1 hP ((euclid_int hP h).elim id id)

include hp hp1 hP hc hD in
/-- **Principal prime, f₀ → f₀.** -/
def pair00 : FPair (f0 qm dm) (f0 qm dm) p where
  A := P0 qm dm a b
  B := Q0 qm dm a b
  A' := Q0 qm dm a b
  B' := P0 qm dm a b
  hp1 := hp1
  hP := hP
  hFb := f0_bound qm dm
  hGb := f0_bound qm dm
  hFs := f0_s qm dm
  hGs := f0_s qm dm
  hFA := fun x y => by unfold P0; dsimp only; rw [← hp]; unfold f0; lib_int
  hGB := fun x y => by unfold Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA1 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA2 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB1 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB2 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hA1 := fun k u v => by unfold P0; dsimp only; lib_int
  hA2 := fun k u v => by unfold P0; dsimp only; lib_int
  hFA' := fun x y => by unfold Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hGB' := fun x y => by unfold P0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA1' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA2' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB1' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB2' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hA1' := fun k u v => by unfold Q0; dsimp only; lib_int
  hA2' := fun k u v => by unfold Q0; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd0 qm dm hp hp1 hP hc
    have prod : IDv (p : Int) ((a * x - Qi qm * Di dm * (b * y)) * (a * y - b * x)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * y) (-(a * b))) (by rw [← hp]; unfold f0; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      right
      have h1 : IDv (p : Int) (a * (a * y + b * x + b * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold f0; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - Qi qm * Di dm * (b * y)) && dB p (a * y + b * x + b * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      left
      have h1 : IDv (p : Int) (a * ((a + b) * x + Qi qm * Di dm * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (Qi qm * Di dm * b)) (by rw [← hp]; unfold f0; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p ((a + b) * x + Qi qm * Di dm * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd0 qm dm hp hp1 hP hD
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold P0 Q0; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold P0 Q0; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + Qi qm * Di dm * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (Qi qm * Di dm * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (a * x - Qi qm * Di dm * (b * y)) && dB p (a * y + b * x + b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(Qi qm * Di dm * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx (a + b) b) (by lib_int))]; rfl

include hp hp1 hP hc hD in
/-- **Principal prime, f_Q → f_Q.** -/
def pair11 : FPair (fQ qm dm) (fQ qm dm) p where
  A := P1 qm dm a b
  B := Q1 qm dm a b
  A' := Q1 qm dm a b
  B' := P1 qm dm a b
  hp1 := hp1
  hP := hP
  hFb := fQ_bound qm dm
  hGb := fQ_bound qm dm
  hFs := fQ_s qm dm
  hGs := fQ_s qm dm
  hFA := fun x y => by unfold P1; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hGB := fun x y => by unfold Q1; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hBA1 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA2 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB1 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB2 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hA1 := fun k u v => by unfold P1; dsimp only; lib_int
  hA2 := fun k u v => by unfold P1; dsimp only; lib_int
  hFA' := fun x y => by unfold Q1; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hGB' := fun x y => by unfold P1; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hBA1' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA2' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB1' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB2' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; lib_int
  hA1' := fun k u v => by unfold Q1; dsimp only; lib_int
  hA2' := fun k u v => by unfold Q1; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd0 qm dm hp hp1 hP hc
    have prod : IDv (p : Int) ((a * x - Di dm * (b * y)) * (a * y - Qi qm * (b * x))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * y) (-(a * b))) (by rw [← hp]; unfold f0 fQ; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      right
      have h1 : IDv (p : Int) (a * (a * y + Qi qm * (b * x) + b * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (Qi qm * b)) (by rw [← hp]; unfold f0; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - Di dm * (b * y)) && dB p (a * y + Qi qm * (b * x) + b * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      left
      have h1 : IDv (p : Int) (a * ((a + b) * x + Di dm * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (Di dm * b)) (by rw [← hp]; unfold f0; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p ((a + b) * x + Di dm * (b * y)) && dB p (a * y - Qi qm * (b * x))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd0 qm dm hp hp1 hP hD
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold P1 Q1; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold P1 Q1; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + Di dm * (b * y)) && dB p (a * y - Qi qm * (b * x))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (Di dm * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-(Qi qm * b))) (by lib_int))]; rfl
    · show (dB p (a * x - Di dm * (b * y)) && dB p (a * y + Qi qm * (b * x) + b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(Di dm * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx (a + b) (Qi qm * b)) (by lib_int))]; rfl

end Principal

/-! ### Primes of the class of 𝔞 -/

section ClassA
variable {a b : Int} {p : Nat} (hp : fQ qm dm a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (hQ : ¬ IDv (p : Int) (Qi qm)) (hd : ¬ IDv (p : Int) (Di dm)) (hD : ¬ IDv (p : Int) (4 * (Qi qm * Di dm) - 1))

include hp hp1 in
theorem ab_both1 : IDv (p : Int) a → IDv (p : Int) b → False := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * fQ qm dm u v) := by
    rw [show (p : Int) * ((p : Int) * fQ qm dm u v) = fQ qm dm ((p : Int) * u) ((p : Int) * v) by rw [fQ_s]; lib_int, ← hu, ← hv, hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have := LibGcd.dvd_one' (idv_natAbs ⟨_, e2⟩)
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP hd in
theorem a_ndvd1 : ¬ IDv (p : Int) a := fun ha => by
  have h3 : IDv (p : Int) (Di dm * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(Qi qm * a + b))) (by rw [← hp]; unfold fQ; lib_int)
  cases euclid_int hP h3 with
  | inl h => exact hd h
  | inr h => exact ab_both1 qm dm hp hp1 ha ((euclid_int hP h).elim id id)

include hp hp1 hP hQ in
theorem b_ndvd1 : ¬ IDv (p : Int) b := fun hb => by
  have h2 : IDv (p : Int) (Qi qm * (a * a)) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(a + Di dm * b))) (by rw [← hp]; unfold fQ; lib_int)
  cases euclid_int hP h2 with
  | inl h => exact hQ h
  | inr h => exact ab_both1 qm dm hp hp1 ((euclid_int hP h).elim id id) hb

include hp hp1 hP hd hD in
theorem from_a {z : Int} (h : IDv (p : Int) ((4 * (Qi qm * Di dm) - 1) * a * z)) : IDv (p : Int) z := by
  cases euclid_int hP h with
  | inl h' =>
    cases euclid_int hP h' with
    | inl h'' => exact absurd h'' hD
    | inr h'' => exact absurd h'' (a_ndvd1 qm dm hp hp1 hP hd)
  | inr h' => exact h'

include hp hp1 hP hQ hd hD in
/-- **Prime of the class of 𝔞, f₀ ↔ f_Q.** -/
def pair01 : FPair (f0 qm dm) (fQ qm dm) p where
  A := A01 qm dm a b
  B := B01 qm dm a b
  A' := A01' qm dm a b
  B' := B01' qm dm a b
  hp1 := hp1
  hP := hP
  hFb := f0_bound qm dm
  hGb := fQ_bound qm dm
  hFs := f0_s qm dm
  hGs := fQ_s qm dm
  hFA := fun x y => by unfold A01; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hGB := fun x y => by unfold B01; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hBA1 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold fQ; lib_int
  hBA2 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold fQ; lib_int
  hAB1 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold fQ; lib_int
  hAB2 := fun x y => by unfold A01 B01; dsimp only; rw [← hp]; unfold fQ; lib_int
  hA1 := fun k u v => by unfold A01; dsimp only; lib_int
  hA2 := fun k u v => by unfold A01; dsimp only; lib_int
  hFA' := fun x y => by unfold A01'; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hGB' := fun x y => by unfold B01'; dsimp only; rw [← hp]; unfold f0 fQ; lib_int
  hBA1' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold fQ; lib_int
  hBA2' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold fQ; lib_int
  hAB1' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold fQ; lib_int
  hAB2' := fun x y => by unfold A01' B01'; dsimp only; rw [← hp]; unfold fQ; lib_int
  hA1' := fun k u v => by unfold A01'; dsimp only; lib_int
  hA2' := fun k u v => by unfold A01'; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd1 qm dm hp hp1 hP hd
    have hb := b_ndvd1 qm dm hp hp1 hP hQ
    have prod : IDv (p : Int) ((a * x - Di dm * (b * y)) * (b * x - Qi qm * (a * y))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (-(x * y)) (a * b)) (by rw [← hp]; unfold f0 fQ; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (a * (b * x + b * y + Qi qm * (a * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold fQ; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - Di dm * (b * y)) && dB p (b * x + b * y + Qi qm * (a * y))) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + a * y + Di dm * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y a) (by rw [← hp]; unfold fQ; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + a * y + Di dm * (b * y)) && dB p (b * x - Qi qm * (a * y))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((4 * (Qi qm * Di dm) - 1) * a * x) :=
      idv_eq (idv_lin (idv_lin d1 d2 (2 * (Qi qm * Di dm) - 1) (-(Di dm))) (idv_lin d3 d4 (2 * (Qi qm * Di dm)) (Di dm)) 1 1)
        (by unfold B01 B01'; dsimp only; lib_int)
    have hy : IDv (p : Int) ((4 * (Qi qm * Di dm) - 1) * a * y) :=
      idv_eq (idv_lin (idv_lin d1 d2 1 (2 * Di dm)) (idv_lin d3 d4 (-1) (-(2 * Di dm))) 1 1) (by unfold B01 B01'; dsimp only; lib_int)
    exact ⟨from_a qm dm hp hp1 hP hd hD hx, from_a qm dm hp hp1 hP hd hD hy⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x - Di dm * (b * y)) && dB p (b * x + b * y + Qi qm * (a * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(Di dm * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy b (b + Qi qm * a)) (by lib_int))]; rfl
    · show (dB p (a * x + a * y + Di dm * (b * y)) && dB p (b * x - Qi qm * (a * y))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (a + Di dm * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hx hy b (-(Qi qm * a))) (by lib_int))]; rfl

end ClassA
end

end LibPairQd

#print axioms LibPairQd.f0_bound
#print axioms LibPairQd.fQ_bound
#print axioms LibPairQd.pair00
#print axioms LibPairQd.pair11
#print axioms LibPairQd.pair01

#print axioms LibPairQd.f0_s
#print axioms LibPairQd.fQ_s
#print axioms LibPairQd.dB_t
#print axioms LibPairQd.ab_both0
#print axioms LibPairQd.b_ndvd0
#print axioms LibPairQd.a_ndvd0
#print axioms LibPairQd.s_ndvd0
#print axioms LibPairQd.ab_both1
#print axioms LibPairQd.a_ndvd1
#print axioms LibPairQd.b_ndvd1
#print axioms LibPairQd.from_a
