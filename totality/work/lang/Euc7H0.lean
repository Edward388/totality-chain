/-
  lang/Euc7H0 — T49 (ℓ = 7, degree-one primes): **one conjugate of a norm-p element vanishes at a root of Φ_7**, and
  the P_1 condition h0 of lang/EisFqF for that conjugate. In a ring E without zero divisors with p·1 = 0 and
  Φ_7(z) = 0, ev_z is multiplicative on ℤ[ζ_7] (Euc7Ev), N x = u·s2u·s4u with u = x·s6x (Euc7Nm), so the product of
  the six values ev_z(x), ev_z(s6x), ev_z(s2x), ev_z(s2s6x), ev_z(s4x), ev_z(s4s6x) is ev_z(N x) = p·1 = 0. For
  w ≠ 1 with w⁷ = 1, Φ_7(w) = 0; reduction mod p commutes with φ_ψ (CycTau.hom_phz) and σ_1 is the identity.
    ev_nm, one_of_six, phi_of_ord, h0_of, h0_six
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc7Div
import lang.Euc7Ev
import lang.CycFrob
import lang.RedP2
import lib.RingTac

namespace Euc7H0

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius Euc7Ev
open Euc7Gal (Z7)
open LibRing (castZ castN)

section Gen

variable {S : Type} (E : CRing S)

/-- ev_z(cm(N x)) is the product of the six conjugate values. -/
theorem ev_nm (z : S) (hz : Phi E z) (x : Z7) :
    evF E z (cm E (Euc7Nm.Nm x)) = E.mul (E.mul (E.mul (evF E z (cm E x)) (evF E z (cm E (Euc7Nm.s6 x)))) (E.mul (evF E z (cm E (Euc7Gal.s2 x))) (evF E z (cm E (Euc7Gal.s2 (Euc7Nm.s6 x)))))) (E.mul (evF E z (cm E (Euc7Nm.s4 x))) (evF E z (cm E (Euc7Nm.s4 (Euc7Nm.s6 x))))) := by
  unfold Euc7Nm.Nm
  rw [Euc7Gal.s2_mul, Euc7Nm.s4_mul, cm_mul E, ev_mul E z hz, cm_mul E, ev_mul E z hz, cm_mul E, ev_mul E z hz,
    cm_mul E, ev_mul E z hz, cm_mul E, ev_mul E z hz]

/-- **one of the six conjugates of x vanishes at z** when N x = p and p·1 = 0. -/
theorem one_of_six (hF : NoZD E) (z : S) (hz : Phi E z) (x : Z7) (p : Nat)
    (hN : Euc7Div.NN x = Int.ofNat p) (hp : castN E p = E.zero) :
    evF E z (cm E x) = E.zero ∨
      evF E z (cm E (Euc7Nm.s6 x)) = E.zero ∨
      evF E z (cm E (Euc7Gal.s2 x)) = E.zero ∨
      evF E z (cm E (Euc7Gal.s2 (Euc7Nm.s6 x))) = E.zero ∨
      evF E z (cm E (Euc7Nm.s4 x)) = E.zero ∨
      evF E z (cm E (Euc7Nm.s4 (Euc7Nm.s6 x))) = E.zero := by
  have hc : cm E (Euc7Nm.Nm x) = (castN E p, E.zero, E.zero, E.zero, E.zero, E.zero) := by
    rw [Euc7Nm.nm_coord]
    show (castZ E (Euc7Div.NN x), castZ E 0, castZ E 0, castZ E 0, castZ E 0, castZ E 0) = _
    rw [hN]
    rfl
  have h1 : evF E z (cm E (Euc7Nm.Nm x)) = E.zero := by
    rw [hc, hp]
    show E.add (E.add (E.add (E.add (E.add E.zero (E.mul E.zero z)) (E.mul E.zero (E.mul z z))) (E.mul E.zero (E.mul (E.mul z z) z)))
      (E.mul E.zero (E.mul (E.mul (E.mul z z) z) z))) (E.mul E.zero (E.mul (E.mul (E.mul (E.mul z z) z) z) z)) = E.zero
    lib_ring
  rw [ev_nm E z hz x] at h1
  match hF _ _ h1 with
  | Or.inl hA =>
    match hF _ _ hA with
    | Or.inl hB =>
      match hF _ _ hB with
      | Or.inl h => exact (.inl h)
      | Or.inr h => exact (.inr (.inl h))
    | Or.inr hB =>
      match hF _ _ hB with
      | Or.inl h => exact (.inr (.inr (.inl h)))
      | Or.inr h => exact (.inr (.inr (.inr (.inl h))))
  | Or.inr hA =>
    match hF _ _ hA with
    | Or.inl h => exact (.inr (.inr (.inr (.inr (.inl h)))))
    | Or.inr h => exact (.inr (.inr (.inr (.inr (.inr h)))))

end Gen

/-- **Φ_7(w) = 0** for w⁷ = 1, w ≠ 1 in a ring without zero divisors. -/
theorem phi_of_ord {S : Type} (E : CRing S) (hF : NoZD E) (w : S) (h7 : pw E w 7 = E.one) (h1 : w ≠ E.one) :
    Phi E w := by
  have e : E.mul (E.add w (E.neg E.one)) (E.add (E.add (E.add (E.add (E.add (E.add E.one w) (E.mul w w)) (E.mul (E.mul w w) w)) (E.mul (E.mul (E.mul w w) w) w)) (E.mul (E.mul (E.mul (E.mul w w) w) w) w)) (E.mul (E.mul (E.mul (E.mul (E.mul w w) w) w) w) w)) = E.zero := by
    calc _ = E.add (pw E w 7) (E.neg E.one) := by
          show _ = E.add (E.mul (E.mul (E.mul (E.mul (E.mul (E.mul (E.mul E.one w) w) w) w) w) w) w) (E.neg E.one)
          lib_ring
      _ = E.zero := by rw [h7]; lib_ring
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
    (x : Z7) (hx : evF (ring (J + 1)) (RedP2.red J M ψ) (cm (ring (J + 1)) x) = (ring (J + 1)).zero) :
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift x))) = (ring (J + 1)).zero := by
  rw [CycFrob.gsig_id LibInt.intR 6,
    CycTau.hom_phz (ring M) (ring (J + 1)) (RedP2.red J M) (RedP2.red_add J M k hk) (RedP2.red_mul J M k hk)
      (RedP2.red_one J M k hk), phz_lift (ring (J + 1)) _ hw]
  exact hx

/-- **one of the six conjugates of a norm-p element satisfies h0**. -/
theorem h0_six (J M k : Nat) (hk : M + 1 = (J + 1 + 1) * k) (hF : NoZD (ring (J + 1)))
    (hp : castN (ring (J + 1)) (J + 1 + 1) = (ring (J + 1)).zero) (ψ : Zp M)
    (h7 : pw (ring (J + 1)) (RedP2.red J M ψ) 7 = (ring (J + 1)).one) (h1 : RedP2.red J M ψ ≠ (ring (J + 1)).one)
    (x : Z7) (hN : Euc7Div.NN x = Int.ofNat (J + 1 + 1)) :
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift x))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift (Euc7Nm.s6 x)))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift (Euc7Gal.s2 x)))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift (Euc7Gal.s2 (Euc7Nm.s6 x))))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift (Euc7Nm.s4 x)))) = (ring (J + 1)).zero ∨
    RedP2.red J M (CycEis.phz (ring M) 6 ψ (CycGal.gsig LibInt.intR 6 (ring 6).one (lift (Euc7Nm.s4 (Euc7Nm.s6 x))))) = (ring (J + 1)).zero := by
  have hw := phi_of_ord (ring (J + 1)) hF _ h7 h1
  match one_of_six (ring (J + 1)) hF _ hw x (J + 1 + 1) hN hp with
  | (.inl h) => exact (.inl (h0_of J M k hk ψ hw _ h))
  | (.inr (.inl h)) => exact (.inr (.inl (h0_of J M k hk ψ hw _ h)))
  | (.inr (.inr (.inl h))) => exact (.inr (.inr (.inl (h0_of J M k hk ψ hw _ h))))
  | (.inr (.inr (.inr (.inl h)))) => exact (.inr (.inr (.inr (.inl (h0_of J M k hk ψ hw _ h)))))
  | (.inr (.inr (.inr (.inr (.inl h))))) => exact (.inr (.inr (.inr (.inr (.inl (h0_of J M k hk ψ hw _ h))))))
  | (.inr (.inr (.inr (.inr (.inr h))))) => exact (.inr (.inr (.inr (.inr (.inr (h0_of J M k hk ψ hw _ h))))))

end Euc7H0

#print axioms Euc7H0.ev_nm
#print axioms Euc7H0.one_of_six
#print axioms Euc7H0.phi_of_ord
#print axioms Euc7H0.h0_of
#print axioms Euc7H0.h0_six
