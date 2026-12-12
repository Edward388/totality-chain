/-
  lang/PeriodDvd — the degree of an irreducible factor of X^(ℓ^n) − X divides n (LGL P2d-0, T4, Tr23e-1: irreducible
  polynomials of degree 2^m over 𝔽_ℓ). For h̄ = (h0 :: hs) ++ [1] irreducible of degree d over ℤ/ℓ and θ = y in
  𝔽_ℓ[y]/(h̄):
      θ^(ℓ^n) = θ  ⇒  n = d q for some q                                                        (period_dvd)
  (θ^(ℓ^d) = θ, lang/FrobPeriod, reduces n modulo d; a remainder 0 < r < d would give θ^(ℓ^r) = θ against the distinct
  Frobenius orbit, lang/FrobOrbit.orbit_q), and
      h̄ | X^(ℓ^n) − X  ⇒  d | n.                                                                  (dvd_period)
    period_aux, period_dvd, qred_G, dvd_period
  Lean 4 core plus lang/FrobDiv; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobDiv

namespace PeriodDvd

open DetChain
open Found.Mot60 (ZTest PolT mk polRing)
open AdjRootZ (iota theta)
open PolQuotZ (QT qRing qred Gm)
open FrobHom (fi)

theorem period_aux (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))) :
    ∀ F n, n ≤ F → fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j n (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
      = theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) → Exists fun q => n = (hs.length + 1) * q
  | 0, 0, _, _ => Exists.intro 0 rfl
  | 0, _ + 1, hn, _ => absurd hn (Nat.not_succ_le_zero _)
  | F + 1, n, hn, hf => by
    cases Nat.lt_or_ge n (hs.length + 1) with
    | inl hlt =>
      cases n with
      | zero => exact Exists.intro 0 rfl
      | succ s =>
        exact (FrobOrbit.orbit_q j hpr h0 hs hirr 0 s (Nat.le_of_lt_succ hlt) hf.symm).elim
    | inr hge =>
      obtain ⟨n', e⟩ := UnramGal.le_ex hge
      have hf' : fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j n' (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
          = theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) := by
        rw [e, FrobHom.fi_comp, FrobPeriod.fi_period j hpr h0 hs hirr] at hf
        exact hf
      have hle : n' ≤ F := by
        rw [e, UnramGal.succ_add'] at hn
        exact Nat.le_trans (Nat.le_add_left n' hs.length) (Nat.le_of_succ_le_succ hn)
      obtain ⟨q, hq⟩ := period_aux j hpr h0 hs hirr F n' hle hf'
      refine Exists.intro (q + 1) ?_
      rw [e, hq]
      exact FrobPeriod.add_comm' (hs.length + 1) ((hs.length + 1) * q)

/-- **θ^(ℓ^n) = θ ⇒ d | n.** -/
theorem period_dvd (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (n : Nat) (hf : fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j n (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
      = theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) : Exists fun q => n = (hs.length + 1) * q :=
  period_aux j hpr h0 hs hirr n n (Nat.le_refl n) hf

/-- the class of h ++ [1] is 0. -/
theorem qred_G {R : Type} (K : CRing R) (Z : ZTest K) (h : List R) : qred K Z h (Gm K Z h) = (qRing K Z h).zero :=
  (AdjRootZ.ev_class K Z h (h ++ [K.one])).symm.trans (AdjRootZ.theta_root K Z h)

/-- **h̄ | X^(ℓ^n) − X ⇒ d | n.** -/
theorem dvd_period (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (n : Nat) (Q : PolT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)))
    (hQ : (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).add
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
          (List.replicate ((j + 1 + 1) ^ n) (ZMod.ring (j + 1)).zero ++ [(ZMod.ring (j + 1)).one]))
        ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).neg
          (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) [(ZMod.ring (j + 1)).zero, (ZMod.ring (j + 1)).one]))
      = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul Q
          (Gm (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) :
    Exists fun q => n = (hs.length + 1) * q := by
  have e := congrArg (qred (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) hQ
  rw [AdjRootZ.qred_add, AdjRootZ.qred_neg, FrobDiv.qred_pw, AdjRootZ.qred_mul, qred_G] at e
  apply period_dvd j hpr h0 hs hirr n
  rw [FrobDiv.fi_pw]
  have e' : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).add
      (Frobenius.pw (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) ((j + 1 + 1) ^ n))
      ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).neg (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).zero := by
    have e2 : qred (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) [(ZMod.ring (j + 1)).zero, (ZMod.ring (j + 1)).one])
        = theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) := rfl
    rw [e2] at e
    exact e.trans (by lib_ring)
  calc Frobenius.pw (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) ((j + 1 + 1) ^ n)
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).add
          ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).add
            (Frobenius.pw (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) ((j + 1 + 1) ^ n))
            ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).neg (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))))
          (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) := by lib_ring
    _ = theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) := by
        rw [e']
        lib_ring

end PeriodDvd

#print axioms PeriodDvd.period_aux
#print axioms PeriodDvd.period_dvd
#print axioms PeriodDvd.qred_G
#print axioms PeriodDvd.dvd_period
