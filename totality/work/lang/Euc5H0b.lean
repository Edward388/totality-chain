/-
  lang/Euc5H0b — T49 (ℓ = 5, degree-one primes): **the P_1 condition h0 of lang/EisFqF for one conjugate**.
  For w ≠ 1 with w^5 = 1 in a ring without zero divisors, Φ_5(w) = 0 (since (w − 1)Φ_5(w) = w^5 − 1).
  Reduction mod p commutes with φ_ψ (CycTau.hom_phz), σ_1 is the identity (CycFrob.gsig_id), and φ_w ∘ lift = ev_w ∘ cm
  (Euc5Ev.phz_lift); with Euc5H0.one_of_four, one of x, σ₄x, σ₂x, σ₃x satisfies red φ_ψ(σ_1 lift x') = 0.
    phi_of_ord, h0_of, h0_four
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc5H0
import lang.CycFrob
import lang.RedP2
import lib.RingTac

namespace Euc5H0b

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius Euc5Ev
open LibRing (castZ castN)

/-- **Φ_5(w) = 0** for w^5 = 1, w ≠ 1 in a ring without zero divisors. -/
theorem phi_of_ord {S : Type} (E : CRing S) (hF : NoZD E) (w : S) (h5 : pw E w 5 = E.one) (h1 : w ≠ E.one) :
    Phi E w := by
  have e : E.mul (E.add w (E.neg E.one)) (E.add (E.add (E.add (E.add E.one w) (E.mul w w)) (E.mul (E.mul w w) w))
      (E.mul (E.mul (E.mul w w) w) w)) = E.zero := by
    calc _ = E.add (pw E w 5) (E.neg E.one) := by
          show _ = E.add (E.mul (E.mul (E.mul (E.mul (E.mul E.one w) w) w) w) w) (E.neg E.one)
          lib_ring
      _ = E.zero := by rw [h5]; lib_ring
  match hF _ _ e with
  | Or.inr h => exact h
  | Or.inl h =>
    have hw1 : w = E.one :=
      calc w = E.add (E.add w (E.neg E.one)) E.one := by lib_ring
        _ = E.add E.zero E.one := by rw [h]
        _ = E.one := by lib_ring
    exact absurd hw1 h1

/-- **red φ_ψ(σ_1 lift x) = ev_(red ψ)(x)**, so it vanishes when the evaluation does. -/
theorem h0_of (J M k : Nat) (hk : M + 1 = (J + 1 + 1) * k) (ψ : Zp M) (hw : Phi (ring (J + 1)) (RedP2.red J M ψ))
    (x : Int × Int × Int × Int) (hx : evF (ring (J + 1)) (RedP2.red J M ψ) (cm (ring (J + 1)) x) = (ring (J + 1)).zero) :
    RedP2.red J M (CycEis.phz (ring M) 4 ψ (CycGal.gsig LibInt.intR 4 (ring 4).one (lift x))) = (ring (J + 1)).zero := by
  rw [CycFrob.gsig_id LibInt.intR 4,
    CycTau.hom_phz (ring M) (ring (J + 1)) (RedP2.red J M) (RedP2.red_add J M k hk) (RedP2.red_mul J M k hk)
      (RedP2.red_one J M k hk), phz_lift (ring (J + 1)) _ hw]
  exact hx

/-- **one of the four conjugates of a norm-p element satisfies h0**. -/
theorem h0_four (J M k : Nat) (hk : M + 1 = (J + 1 + 1) * k) (hF : NoZD (ring (J + 1)))
    (hp : castN (ring (J + 1)) (J + 1 + 1) = (ring (J + 1)).zero) (ψ : Zp M)
    (h5 : pw (ring (J + 1)) (RedP2.red J M ψ) 5 = (ring (J + 1)).one) (h1 : RedP2.red J M ψ ≠ (ring (J + 1)).one)
    (x : Int × Int × Int × Int) (hN : Euc5Bal.Nq x = Int.ofNat (J + 1 + 1)) :
    RedP2.red J M (CycEis.phz (ring M) 4 ψ (CycGal.gsig LibInt.intR 4 (ring 4).one (lift x))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 4 ψ (CycGal.gsig LibInt.intR 4 (ring 4).one (lift (Euc5Norm.cj x)))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 4 ψ (CycGal.gsig LibInt.intR 4 (ring 4).one (lift (Euc5Norm.sg2 x)))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 4 ψ (CycGal.gsig LibInt.intR 4 (ring 4).one (lift (Euc5Norm.sg3 x)))) = (ring (J + 1)).zero := by
  have hw := phi_of_ord (ring (J + 1)) hF _ h5 h1
  match Euc5H0.one_of_four (ring (J + 1)) hF _ hw x (J + 1 + 1) hN hp with
  | Or.inl h => exact Or.inl (h0_of J M k hk ψ hw _ h)
  | Or.inr (Or.inl h) => exact Or.inr (Or.inl (h0_of J M k hk ψ hw _ h))
  | Or.inr (Or.inr (Or.inl h)) => exact Or.inr (Or.inr (Or.inl (h0_of J M k hk ψ hw _ h)))
  | Or.inr (Or.inr (Or.inr h)) => exact Or.inr (Or.inr (Or.inr (h0_of J M k hk ψ hw _ h)))

end Euc5H0b

#print axioms Euc5H0b.phi_of_ord
#print axioms Euc5H0b.h0_of
#print axioms Euc5H0b.h0_four
