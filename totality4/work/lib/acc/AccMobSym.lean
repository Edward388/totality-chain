/-
  lib/acc/AccMobSym.lean — T46 shared library, P vs NP cell 5' (round 723). **Moebius coefficients of a mod-6 count gate.**
  For a gate x -> h (|x and S| mod 6) (h coded as the 6-bit number m), the F_2 Moebius coefficient of a size-d monomial
  T within S is the xor over all U subset of T of h (|U| mod 6). Built by deciding each of the d elements of T in or out
  (msum m d k, k = elements taken so far). It equals the Lucas sum acoef m d for d <= 6 (msum_eq_acoef, all 64 h), so a
  gate whose pair coefficient is 1 has a nonzero size-d coefficient for some d in 3..6 (gate_pair_high).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasCoef
namespace LibAccMobSym
set_option autoImplicit false
open LibAccLucasCoef (hb acoef and_l and_r pair_forces_high)

/-- xor over all subsets U of d further elements of h ((k + |U|) mod 6). -/
def msum (m : Nat) : Nat → Nat → Bool
  | 0, k => hb m (k % 6)
  | d + 1, k => xor (msum m d k) (msum m d (k + 1))

/-- The Moebius coefficient of a size-d monomial of the gate (k = 0). -/
def mcoef (m d : Nat) : Bool := msum m d 0

theorem msum_succ (m d k : Nat) : msum m (d + 1) k = xor (msum m d k) (msum m d (k + 1)) := rfl

def okAll : Nat → Bool
  | 0 => true
  | j + 1 => (Nat.beq 0 0 && (mcoef j 2 == acoef j 2) && (mcoef j 3 == acoef j 3) && (mcoef j 4 == acoef j 4)
      && (mcoef j 5 == acoef j 5) && (mcoef j 6 == acoef j 6)) && okAll j

theorem okAll_64 : okAll 64 = true := rfl

theorem beq_eq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem okAll_spec : ∀ k, okAll k = true → ∀ j, j < k →
    (Nat.beq 0 0 && (mcoef j 2 == acoef j 2) && (mcoef j 3 == acoef j 3) && (mcoef j 4 == acoef j 4)
      && (mcoef j 5 == acoef j 5) && (mcoef j 6 == acoef j 6)) = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    cases Nat.lt_or_ge j k with
    | inl hl => exact okAll_spec k (and_r h) j hl
    | inr hg =>
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e]; exact and_l h

/-- **The Moebius coefficient equals the Lucas sum (degrees 2..6, all 64 gate functions).** -/
theorem msum_eq_acoef (m : Nat) (hm : m < 64) :
    mcoef m 2 = acoef m 2 ∧ mcoef m 3 = acoef m 3 ∧ mcoef m 4 = acoef m 4 ∧ mcoef m 5 = acoef m 5
      ∧ mcoef m 6 = acoef m 6 := by
  have h := okAll_spec 64 okAll_64 m hm
  exact ⟨beq_eq (and_r (and_l (and_l (and_l (and_l h))))), beq_eq (and_r (and_l (and_l (and_l h)))),
    beq_eq (and_r (and_l (and_l h))), beq_eq (and_r (and_l h)), beq_eq (and_r h)⟩

/-- **A gate with a nonzero pair coefficient has a nonzero coefficient in some degree 3..6.** -/
theorem gate_pair_high (m : Nat) (hm : m < 64) (h2 : mcoef m 2 = true) :
    (mcoef m 3 || mcoef m 4 || mcoef m 5 || mcoef m 6) = true := by
  have e := msum_eq_acoef m hm
  rw [e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]
  rw [e.1] at h2
  exact pair_forces_high m hm h2

end LibAccMobSym

#print axioms LibAccMobSym.msum
#print axioms LibAccMobSym.mcoef
#print axioms LibAccMobSym.msum_succ
#print axioms LibAccMobSym.okAll
#print axioms LibAccMobSym.okAll_64
#print axioms LibAccMobSym.beq_eq
#print axioms LibAccMobSym.okAll_spec
#print axioms LibAccMobSym.msum_eq_acoef
#print axioms LibAccMobSym.gate_pair_high
