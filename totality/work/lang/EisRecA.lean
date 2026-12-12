/-
  lang/EisRecA — T49 (every odd prime ℓ, symbol form): **Eisenstein's reciprocity for the primary element A**.
  A = Π_(i ≤ ℓ−2) J(χ^i, χ)·χ(−1) ∈ ℤ[C_ℓ] (primary, lang/CycPrim), E = 𝔽_q[C_ℓ]/(N), u = [σ].
  x = q^(−e) ∈ 𝔽_p. If the symbol of x at P_c is u^(k_c), i.e. (z^c)^(k_c) = x^((p−1)/ℓ) (z = g^((p−1)/ℓ)),
  and v_c + c + 1 = ℓ (v_c = v_(P_c)(A), lang/ValC5.A_val_all), then
    eis_recip_A   φ_u(A)^M = u^(Σ_c k_c v_c) = Π_c (u^(k_c))^(v_c)        (q^e = ℓM + 1, (q − 1) | M)
  i.e. (A/𝔮)_ℓ = (x/A)_ℓ with (x/A)_ℓ := Π_c (x/P_c)^(v_(P_c)(A)): lang/CycFq.cyc_eis_fq + lang/SymPsi.psi_stick.
  Lean 4 core only, no axioms.
-/
import lang.SymPsi
import lang.CycFq

namespace EisRecA

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

/-- **Eisenstein's reciprocity for A (symbol form)**: φ_u(A)^M = u^(Σ_c k_c v_(P_c)(A)). -/
theorem eis_recip_A (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (m t : Nat) (hℓ : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    (hN : j + 1 + 1 = (m + 1 + 1 + 1) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (m + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s)
    (k v : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1) :
    pw (CycRing.cyc (ring (k' + 1)) (m + 1 + 1))
        (CycEis.phz (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (m + 1 + 1) (CycUnit.u (ring (k' + 1)) (m + 1 + 1))
          (EisBridge.AA (gring LibInt.intR (m + 1 + 1)) j (CycPrim.chi (m + 1 + 1) j g) (m + 1))) M
      = pw (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1)) (SymProdW.T k v (m + 1 + 1)) := by
  rw [← CycFq.cyc_eis_fq j g hpr hg (m + 1) t hℓ hN k' hq e hQ M hqn hp s hs]
  exact SymPsi.psi_stick (j + 1) m t g hg hN hpr hℓ (CycRing.cyc (ring (k' + 1)) (m + 1 + 1))
    (CycUnit.u (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u_ell (ring (k' + 1)) (m + 1 + 1)) _
    (DLog.pw_ne_zero (j + 1) hpr _ hQ (j + 1)) k v hk hv

end EisRecA

#print axioms EisRecA.eis_recip_A
