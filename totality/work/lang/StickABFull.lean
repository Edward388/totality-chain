/-
  lang/StickABFull — T49 (O3'): **element-level Stickelberger, A ≡ ±σ^j·B (mod N)**, in the setting of StickElem:
  ℓ = ms + 3, p = j + 3 primes with ℓ | p − 1, M + 1 = p^(ℓ−2), α ∈ ℤ[C_ℓ] of norm p lying in P_1,
  A the primary element (ValC5), B = Π_(d ≤ (ℓ−1)/2) (σ_d α)^(ℓ−1−d) (σ_(−d) α)^(d−1).
    stick_ab_full   ∃ j ε, ε = ±1 ∧ A ≡ ε σ^j B (mod N)      (StickElem.stick_elem + StickAB.u_delta + StickAB.ab_rel)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.StickAB

namespace StickABFull

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem stick_ab_full (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
    (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
    (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (ms t h' : Nat) (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1)
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 = (h' + 1) + (h' + 1))
    (hPk : pw (ring M) (ExactP2.P (j + 1) M) (ms + 1) = (ring M).zero) (hlt : j + 1 + 1 + 1 < M + 1)
    (hzl : pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (ms + 1 + 1 + 1) = (ring M).one)
    (α : V Int (ms + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1) → Zp (ms + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1) (NormEval.nrm (ms + 1 + 1) α (BbarVal.nlist (ms + 1 + 1) iv (StickQs.qsL (ms + 1) 0 (ms + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1)).one))
    (h0 : RedP2.red (j + 1) M (ConjUnit.Y M (ms + 1 + 1) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) α (ring (ms + 1 + 1)).one)
      = (ring (j + 1 + 1)).zero)
    (hMk : LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) (ms + 1) = Int.ofNat (M + 1))
    (hzo : OrdMul.Ord (ring (j + 1 + 1)) (RedP2.red (j + 1) M (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g)) (ms + 1 + 1 + 1)) :
    ∃ jj ε, (ε = 1 ∨ ε = -1) ∧ ModN.ModN (ms + 1 + 1) (StickElem.A j g ms)
      (gmul LibInt.intR (ms + 1 + 1) (mono LibInt.intR (ms + 1 + 1) jj ε) (StickElem.B ms h' α)) := by
  obtain ⟨u, hu, c', _, _, _, hoh⟩ := StickElem.stick_elem j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg ms t h' hℓ hN hh hPk hlt
    hzl α iv hNα h0 hMk hzo
  obtain ⟨jj, ε, hε, hud⟩ := StickAB.u_delta (ms + 1 + 1) u c' hoh
  have hcj : h' + 1 ≤ ms + 1 := Nat.le_of_succ_le_succ
    (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le h')) (h' + 1)) (Nat.le_of_eq hh.symm))
  obtain ⟨sB, hB⟩ := NormHyp.norm_hyp (ms + 1 + 1) α iv (ms + 1) (j + 1 + 1 + 1) _
      (StickQs.sums_qsL (ms + 1) (h' + 1) 0 (ms + 1) hcj (by lib_nat)) hNα
  have hBB : ∀ b, gt LibInt.intR (ms + 1 + 1)
      (gmul LibInt.intR (ms + 1 + 1) (StickElem.B ms h' α) (StickBB.J (ms + 1 + 1) (StickElem.B ms h' α))) b
      = Int.ofNat (M + 1) * delta LibInt.intR b (ring (ms + 1 + 1)).zero + sB := fun b =>
    (hB b).trans (by rw [hMk])
  exact ⟨jj, ε, hε, StickAB.ab_rel (ms + 1 + 1) (StickElem.A j g ms) (StickElem.B ms h' α) u (Int.ofNat (M + 1)) _ sB
    (fun h => Nat.noConfusion (Int.ofNat.inj h)) hu hBB jj ε c' hud⟩

end StickABFull

#print axioms StickABFull.stick_ab_full
