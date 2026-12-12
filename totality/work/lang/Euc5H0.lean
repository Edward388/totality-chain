/-
  lang/Euc5H0 — T49 (ℓ = 5, degree-one primes): **one conjugate of a norm-p element vanishes at a root of Φ_5**.
  In a ring E without zero divisors with p·1 = 0 and Φ_5(z) = 0, ev_z is multiplicative on ℤ[ζ_5] (Euc5Ev), and
  ev_z(x)·ev_z(σ₄x)·ev_z(σ₂x)·ev_z(σ₃x) = ev_z(N x) = p·1 = 0; so one of the four factors is 0.
    ev_nm, one_of_four
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc5Ev
import lang.Euc5Norm
import lang.Euc5Bal
import lib.RingTac

namespace Euc5H0

open FTAChain DetChain Euc5Ev
open LibRing (castZ castN)

variable {S : Type} (E : CRing S)

/-- ev_z(cm(N x)) is the product of the four conjugate values. -/
theorem ev_nm (z : S) (hz : Phi E z) (x : Int × Int × Int × Int) :
    evF E z (cm E (Euc5Norm.Nm x)) = E.mul (E.mul (E.mul (evF E z (cm E x)) (evF E z (cm E (Euc5Norm.cj x))))
      (evF E z (cm E (Euc5Norm.sg2 x)))) (evF E z (cm E (Euc5Norm.sg3 x))) := by
  unfold Euc5Norm.Nm
  rw [cm_mul E, ev_mul E z hz, cm_mul E, ev_mul E z hz, cm_mul E, ev_mul E z hz]

/-- **one of the four conjugates of x vanishes at z** when N x = p and p·1 = 0. -/
theorem one_of_four (hF : NoZD E) (z : S) (hz : Phi E z) (x : Int × Int × Int × Int) (p : Nat)
    (hN : Euc5Bal.Nq x = Int.ofNat p) (hp : castN E p = E.zero) :
    evF E z (cm E x) = E.zero ∨ evF E z (cm E (Euc5Norm.cj x)) = E.zero ∨
      evF E z (cm E (Euc5Norm.sg2 x)) = E.zero ∨ evF E z (cm E (Euc5Norm.sg3 x)) = E.zero := by
  have hc : cm E (Euc5Norm.Nm x) = (castN E p, E.zero, E.zero, E.zero) := by
    rw [Euc5Norm.nm_coord]
    show (castZ E (Euc5Form.N5 x.1 x.2.1 x.2.2.1 x.2.2.2), castZ E 0, castZ E 0, castZ E 0) = _
    rw [show Euc5Form.N5 x.1 x.2.1 x.2.2.1 x.2.2.2 = Int.ofNat p from hN]
    rfl
  have h1 : evF E z (cm E (Euc5Norm.Nm x)) = E.zero := by
    rw [hc, hp]
    show E.add (E.add (E.add E.zero (E.mul E.zero z)) (E.mul E.zero (E.mul z z))) (E.mul E.zero (E.mul (E.mul z z) z)) = E.zero
    lib_ring
  rw [ev_nm E z hz x] at h1
  match hF _ _ h1 with
  | Or.inr h => exact Or.inr (Or.inr (Or.inr h))
  | Or.inl h =>
    match hF _ _ h with
    | Or.inr h' => exact Or.inr (Or.inr (Or.inl h'))
    | Or.inl h' =>
      match hF _ _ h' with
      | Or.inl h'' => exact Or.inl h''
      | Or.inr h'' => exact Or.inr (Or.inl h'')

end Euc5H0

#print axioms Euc5H0.ev_nm
#print axioms Euc5H0.one_of_four
