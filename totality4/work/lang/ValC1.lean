/-
  lang/ValC1 — T49/T54 (step 9): **Teichmüller Jacobi sums modulo p^N, every exponent pair**, towards v_(P_c)(A) for all c.
  ψ_e = TeichN.psiN (j + 1) M (N'' + 1) e on ℤ/p^N, p = j + 3:
    pw_per        x^(e + 1 + (p − 1)) = x^(e + 1) in 𝔽_p
    psiN_per      ψ_(e + 1 + (p − 1)) = ψ_(e + 1)                        (exponents of ψ only matter modulo p − 1)
    teich_val1    J(ψ_(a+1), ψ_(b+1)) = P·u, red u ≠ 0  when a + 1 + b + 1 ≤ p − 2 and g^(a+1), g^(b+1), g^(a+b+2) ≠ 1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ValA2

namespace ValC1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
  (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)

include hpr in
theorem pw_per (x : Zp (j + 1 + 1)) (e : Nat) :
    pw (ring (j + 1 + 1)) x (e + 1 + (j + 1 + 1)) = pw (ring (j + 1 + 1)) x (e + 1) := by
  rw [show e + 1 + (j + 1 + 1) = e + (j + 1 + 1 + 1) by lib_nat, HasseCM.pw_add', ZMod.fermat (j + 1) hpr x]
  rfl

include hk hN0 hpr in
/-- **exponents of ψ matter only modulo p − 1**. -/
theorem psiN_per (e : Nat) (x : Zp (j + 1 + 1)) :
    TeichN.psiN (j + 1) M (N'' + 1) (e + 1 + (j + 1 + 1)) x = TeichN.psiN (j + 1) M (N'' + 1) (e + 1) x := by
  rw [show e + 1 + (j + 1 + 1) = 1 * (e + 1 + (j + 1 + 1)) by lib_nat, ← ValA1.psiN_exp,
    ← ValA1.psiN_pw j M k (N'' + 1) hk hN0 1 x, pw_per j hpr x e, ValA1.psiN_pw j M k (N'' + 1) hk hN0 1 x,
    ValA1.psiN_exp, show 1 * (e + 1) = e + 1 by lib_nat]

include hk₂ hM₂ hpr in
/-- **J(ψ_(a+1), ψ_(b+1)) has P-valuation exactly one modulo p^N** (a + b + 2 ≤ p − 2). -/
theorem teich_val1 (a b : Nat) (he2 : a + 1 + (b + 1) ≤ j + 1) (g : Zp (j + 1 + 1)) (hg : g ≠ (ring (j + 1 + 1)).zero)
    (hga : pw (ring (j + 1 + 1)) g (a + 1) ≠ (ring (j + 1 + 1)).one)
    (hgb : pw (ring (j + 1 + 1)) g (b + 1) ≠ (ring (j + 1 + 1)).one)
    (hgab : pw (ring (j + 1 + 1)) g (a + 1 + (b + 1)) ≠ (ring (j + 1 + 1)).one)
    (hg3 : pw (ring (j + 1 + 1)) g ((a + 1 + (b + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one) :
    ∃ u, J2 (ring M) j (TeichN.psiN (j + 1) M (N'' + 1) (a + 1)) (TeichN.psiN (j + 1) M (N'' + 1) (b + 1)) =
        (ring M).mul (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) u ∧
      RedP2.red (j + 1) M u ≠ (ring (j + 1 + 1)).zero := by
  have hr : RedP2.red J₂ M (J2 (ring M) j (TeichN.psiN (j + 1) M (N'' + 1) (a + 1)) (TeichN.psiN (j + 1) M (N'' + 1) (b + 1))) =
      J2 (ring (J₂ + 1)) j (TeichChar.psi (j + 1) (J₂ + 1) (a + 1)) (TeichChar.psi (j + 1) (J₂ + 1) (b + 1)) := by
    rw [JprHom.j2_map (ring M) (ring (J₂ + 1)) (RedP2.red J₂ M) j (RedP2.red_add J₂ M k₂ hk₂) (RedP2.red_zero J₂ M k₂ hk₂)
      (RedP2.red_mul J₂ M k₂ hk₂)]
    exact EisBridge.j2_congr _ j _ _ _ _ (fun x => RedPN.r_psiN (j + 1) J₂ M k₂ hk₂ hM₂ hpr N'' _ x)
      (fun x => RedPN.r_psiN (j + 1) J₂ M k₂ hk₂ hM₂ hpr N'' _ x)
  obtain ⟨hred2, hne2⟩ := TeichChar.jac_teich2 j (J₂ + 1) hpr hM₂ a b he2 g hg hga hgb hgab hg3
  apply ValP.val_one (j + 1) M
  · rw [ValA2.red_comp j M J₂ hM₂, hr]; exact hred2
  · intro s h
    apply hne2
    rw [← hr, h, RedP2.red_mul J₂ M k₂ hk₂, TeichRoot.map_pw (ring M) (ring (J₂ + 1)) (RedP2.red J₂ M)
      (RedP2.red_mul J₂ M k₂ hk₂) (RedP2.red_one J₂ M k₂ hk₂), ValA2.r_nsm M J₂ k₂ hk₂]
    show (ring (J₂ + 1)).mul ((ring (J₂ + 1)).mul ((ring (J₂ + 1)).mul (ring (J₂ + 1)).one
      (nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one)) (nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one)) _ = _
    rw [show (ring (J₂ + 1)).mul (ring (J₂ + 1)).one (nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one) =
      nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one by lib_ring, RedP2.P_sq (j + 1) (J₂ + 1) hM₂]
    lib_ring

end ValC1

#print axioms ValC1.pw_per
#print axioms ValC1.psiN_per
#print axioms ValC1.teich_val1
