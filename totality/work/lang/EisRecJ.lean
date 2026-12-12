/-
  lang/EisRecJ — T49 (every odd prime ℓ = m + 3, symbol form, no condition on M): **Eisenstein's reciprocity
  for A with the p-factor kept**. Over E = 𝔽_q[C_ℓ]/(N), u = [σ], q^f = ℓM + 1 (no (q − 1) | M):
    eis_recip_J   (φ_u(A)·J(ψ, ψ)·J(ψ̄, ψ̄))^M = u^(Σ_c k_c v_c)
  where (z^c)^(k_c) = (q^(−f))^((p−1)/ℓ) and v_c + c + 1 = ℓ: (A/𝔮)(J/𝔮)(J̄/𝔮) = (q^(−f)/A)_ℓ
  (lang/CycSym2.cyc_recip_J + lang/SymPsi.psi_stick). Test: work/data/t49/eisreca_test.py.
  Lean 4 core only, no axioms.
-/
import lang.SymPsi
import lang.CycSym2

namespace EisRecJ

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

/-- **Eisenstein's reciprocity for A, p kept as J J̄**. -/
theorem eis_recip_J (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (m t : Nat) (hℓ : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    (hN : j + 1 + 1 = (m + 1 + 1 + 1) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (f : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ f = (m + 1 + 1 + 1) * M + 1)
    (k v : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1) :
    pw (CycRing.cyc (ring (k' + 1)) (m + 1 + 1))
        ((CycRing.cyc (ring (k' + 1)) (m + 1 + 1)).mul
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (m + 1 + 1) (CycUnit.u (ring (k' + 1)) (m + 1 + 1))
            (EisBridge.AA (gring LibInt.intR (m + 1 + 1)) j (CycPrim.chi (m + 1 + 1) j g) (m + 1)))
          ((CycRing.cyc (ring (k' + 1)) (m + 1 + 1)).mul
            (J2 (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) j
              (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1)))
              (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1))))
            (J2 (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) j
              (fun x => CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1)) (iv j x))
              (fun x => CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1)) (iv j x))))) M
      = pw (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1)) (SymProdW.T k v (m + 1 + 1)) := by
  rw [← CycSym2.cyc_recip_J (m + 1) j g hpr hg t (Nat.succ_le_succ (Nat.zero_le m)) hℓ hN k' hq f hQ M hqn]
  exact SymPsi.psi_stick (j + 1) m t g hg hN hpr hℓ (CycRing.cyc (ring (k' + 1)) (m + 1 + 1))
    (CycUnit.u (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u_ell (ring (k' + 1)) (m + 1 + 1)) _
    (DLog.pw_ne_zero (j + 1) hpr _ hQ (j + 1)) k v hk hv

end EisRecJ

#print axioms EisRecJ.eis_recip_J
