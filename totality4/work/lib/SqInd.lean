/-
  lib/SqInd.lean — T46 shared library (G2599a–b, for agent1 (ζ(2s − 2) coefficients in L(f × f) ζ(2s − 2) = ζ(s − 1) L(Sym² f))):
    sqb, sqb_true, sqb_of   Boolean square test: sqb n u = true ↔ ∃ v ≤ u, v·v = n
    nu                      ν(n) = n if n is a square, 0 otherwise (Dirichlet coefficients of ζ(2s − 2))
    nu_sq, nu_nsq           values on squares and non-squares
    nu_mult                 ν is multiplicative (coprime factors of a square are squares, LibCoprimeSq)
    pow_odd_nsq             p prime ⇒ p^(2j+1) is not a square
    nu_even, nu_odd         ν(p^(2j)) = p^(2j), ν(p^(2j+1)) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CoprimeSqL
import lib.AMult

namespace LibSqInd
open LibCoprimeSq LibGcd LibBurnside LibAMult

def sqb (n : Nat) : Nat → Bool
  | 0 => Nat.beq 0 n
  | u + 1 => sqb n u || Nat.beq ((u + 1) * (u + 1)) n

theorem sqb_true (n : Nat) : ∀ u, sqb n u = true → ∃ v, v * v = n
  | 0, h => ⟨0, Nat.eq_of_beq_eq_true h⟩
  | u + 1, h => by
    cases hs : sqb n u with
    | true => exact sqb_true n u hs
    | false =>
      cases hb : Nat.beq ((u + 1) * (u + 1)) n with
      | true => exact ⟨u + 1, Nat.eq_of_beq_eq_true hb⟩
      | false =>
        have h' : (sqb n u || Nat.beq ((u + 1) * (u + 1)) n) = true := h
        rw [hs, hb] at h'
        exact Bool.noConfusion h'

theorem beq_refl' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

theorem sqb_of (n : Nat) : ∀ u v, v ≤ u → v * v = n → sqb n u = true
  | 0, v, hv, h => by
    cases v with
    | zero => show Nat.beq 0 n = true; rw [← h]; rfl
    | succ v => exact absurd hv (Nat.not_succ_le_zero v)
  | u + 1, v, hv, h => by
    show (sqb n u || Nat.beq ((u + 1) * (u + 1)) n) = true
    cases Nat.lt_or_eq_of_le hv with
    | inl hl =>
      rw [sqb_of n u v (Nat.le_of_lt_succ hl) h]; rfl
    | inr he =>
      rw [← h, he, beq_refl']
      cases sqb ((u + 1) * (u + 1)) u <;> rfl

theorem le_sq : ∀ v : Nat, v ≤ v * v
  | 0 => Nat.le_refl 0
  | v + 1 => by
    have h : (v + 1) * (v + 1) = (v + 1) + v * (v + 1) := by lib_nat
    rw [h]; exact Nat.le_add_right _ _

def nu (n : Nat) : Int :=
  match sqb n n with
  | true => (n : Int)
  | false => 0

theorem nu_sq {n : Nat} (h : ∃ v, v * v = n) : nu n = (n : Int) := by
  obtain ⟨v, hv⟩ := h
  have hs : sqb n n = true := sqb_of n n v (by rw [← hv]; exact le_sq v) hv
  unfold nu; rw [hs]

theorem nu_nsq {n : Nat} (h : ¬ ∃ v, v * v = n) : nu n = 0 := by
  cases hs : sqb n n with
  | true => exact absurd (sqb_true n n hs) h
  | false => unfold nu; rw [hs]

theorem cop_symm {a b : Nat} (h : Cop a b) : Cop b a := fun d h1 h2 => h d h2 h1

/-- **ν is multiplicative.** -/
theorem nu_mult (a b : Nat) (hc : Cop a b) : nu (a * b) = nu a * nu b := by
  cases hab : sqb (a * b) (a * b) with
  | true =>
    obtain ⟨z, hz⟩ := sqb_true _ _ hab
    obtain ⟨u, hu⟩ := coprime_sq a b z hc hz.symm
    obtain ⟨w, hw⟩ := coprime_sq b a z (cop_symm hc) (by rw [Nat.mul_comm b a]; exact hz.symm)
    rw [nu_sq ⟨z, hz⟩, nu_sq ⟨u, hu.symm⟩, nu_sq ⟨w, hw.symm⟩]
    rfl
  | false =>
    have hn : ¬ ∃ v, v * v = a * b := fun ⟨v, hv⟩ => by
      rw [sqb_of _ _ v (by rw [← hv]; exact le_sq v) hv] at hab
      exact Bool.noConfusion hab
    rw [nu_nsq hn]
    cases ha : sqb a a with
    | false => unfold nu; rw [ha]; show (0 : Int) = 0 * nu b; generalize nu b = B; lib_int
    | true =>
      cases hb : sqb b b with
      | false => unfold nu; rw [hb]; show (0 : Int) = _ * 0; exact (Int.mul_zero _).symm
      | true =>
        obtain ⟨u, hu⟩ := sqb_true a a ha
        obtain ⟨w, hw⟩ := sqb_true b b hb
        exact absurd ⟨u * w, by rw [← hu, ← hw]; lib_nat⟩ hn

theorem pow_two_mul (p : Nat) : ∀ j, p ^ (2 * j) = p ^ j * p ^ j
  | 0 => rfl
  | j + 1 => by
    have e : p ^ (2 * (j + 1)) = p ^ (2 * j) * p * p := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by lib_nat]; rfl
    rw [e, pow_two_mul p j]
    show p ^ j * p ^ j * p * p = p ^ j * p * (p ^ j * p)
    lib_nat

theorem dvd_of_sq {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : 0 < p) (j u : Nat)
    (h : u * u = p ^ (2 * j + 1)) : p ∣ u := by
  cases LibPrimePow.dvd_dec p u hp0 with
  | inl hd => exact hd
  | inr hnd =>
    have hpp : p ∣ u * u := ⟨p ^ (2 * j), by rw [h]; show p ^ (2 * j) * p = p * p ^ (2 * j); exact Nat.mul_comm _ _⟩
    exact absurd hpp (euclid_nat hP hnd hnd)

theorem base_case {p : Nat} (hp1 : 1 < p) (w : Nat) (h : p * w * (p * w) = p ^ (2 * 0 + 1)) : False := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_one) hp1
  have h1 : (p * w * w) * p = 1 * p := by
    rw [show (p * w * w) * p = p * w * (p * w) by lib_nat, h]; show 1 * p = 1 * p; rfl
  have h2 := nat_cancel hp0 _ _ h1
  have h3 : p ∣ 1 := ⟨w * w, by rw [← h2]; lib_nat⟩
  have h4 := dvd_one' h3
  rw [h4] at hp1; exact Nat.lt_irrefl 1 hp1

theorem step_case {p : Nat} (hp0 : 0 < p) (j w : Nat) (h : p * w * (p * w) = p ^ (2 * (j + 1) + 1)) :
    w * w = p ^ (2 * j + 1) := by
  have e : p ^ (2 * (j + 1) + 1) = p ^ (2 * j + 1) * p * p := by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by lib_nat]; rfl
  rw [e] at h
  have h1 : (w * w * p) * p = (p ^ (2 * j + 1) * p) * p := by
    rw [show w * w * p * p = p * w * (p * w) by lib_nat, h]
  exact nat_cancel hp0 _ _ (nat_cancel hp0 _ _ h1)

/-- **Odd prime powers are not squares.** -/
theorem pow_odd_nsq {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) : ∀ j u, u * u ≠ p ^ (2 * j + 1)
  | 0, u, h => by
    obtain ⟨w, hw⟩ := dvd_of_sq hP (Nat.lt_trans (Nat.zero_lt_one) hp1) 0 u h
    rw [hw] at h
    exact base_case hp1 w h
  | j + 1, u, h => by
    obtain ⟨w, hw⟩ := dvd_of_sq hP (Nat.lt_trans (Nat.zero_lt_one) hp1) (j + 1) u h
    rw [hw] at h
    exact pow_odd_nsq hP hp1 j w (step_case (Nat.lt_trans (Nat.zero_lt_one) hp1) j w h)

theorem nu_even (p j : Nat) : nu (p ^ (2 * j)) = ((p ^ (2 * j) : Nat) : Int) :=
  nu_sq ⟨p ^ j, (pow_two_mul p j).symm⟩

theorem nu_odd {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (j : Nat) : nu (p ^ (2 * j + 1)) = 0 :=
  nu_nsq (fun ⟨v, hv⟩ => pow_odd_nsq hP hp1 j v hv)

end LibSqInd

#print axioms LibSqInd.sqb_true
#print axioms LibSqInd.sqb_of
#print axioms LibSqInd.nu_sq
#print axioms LibSqInd.nu_nsq
#print axioms LibSqInd.nu_mult
#print axioms LibSqInd.pow_two_mul
#print axioms LibSqInd.dvd_of_sq
#print axioms LibSqInd.base_case
#print axioms LibSqInd.step_case
#print axioms LibSqInd.pow_odd_nsq
#print axioms LibSqInd.nu_even
#print axioms LibSqInd.nu_odd

#print axioms LibSqInd.beq_refl'
#print axioms LibSqInd.le_sq
#print axioms LibSqInd.cop_symm
