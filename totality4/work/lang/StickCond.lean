/-
  lang/StickCond — T49 (O3') assembly, conditional form: **if W ∈ ℤ[C_ℓ] vanishes at every z^c in ℤ/p^k and
  W·W̄ ≡ p^(2k) (mod N), then W = p^k·u + sN with u = c'N ± σ^j** (RootsW + UStep).
  With W = A·σ_(−1)(B) the two hypotheses are (v3)–(v4) (valuations) and CycAbar·BBNorm (norms); the conclusion is
  the element-level Stickelberger relation A ≡ ±σ^j B.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.RootsW
import lang.UStep

namespace StickCond

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

theorem stick_cond (J M k' n m : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
    (z : Zp M) (hz : OrdMul.Ord (ring (J + 1)) (RedP2.red J M z) (m + 1 + 1 + 1))
    (hzl : pw (ring M) z (m + 1 + 1 + 1) = (ring M).one)
    (hℓ : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    (W : V Int (m + 1 + 1 + 1))
    (hW : ∀ c, 1 ≤ c → c ≤ m + 1 + 1 → CycEis.phz (ring M) (m + 1 + 1) (pw (ring M) z c) W = (ring M).zero)
    (hX : ∃ s₂, ∀ b, gt LibInt.intR (m + 1 + 1) (gmul LibInt.intR (m + 1 + 1) W (StickBB.J (m + 1 + 1) W)) b
      = Int.ofNat (M + 1) * Int.ofNat (M + 1) * delta LibInt.intR b (ring (m + 1 + 1)).zero + s₂) :
    ∃ u : V Int (m + 1 + 1 + 1), (∀ b, gt LibInt.intR (m + 1 + 1) W b
        = Int.ofNat (M + 1) * gt LibInt.intR (m + 1 + 1) u b + gt LibInt.intR (m + 1 + 1) W (mk (m + 1 + 1) (m + 1 + 1))) ∧
      ∃ c' ε, (ε = 1 ∨ ε = -1) ∧
        UnitCirc1.sm (((L (m + 1 + 1)).map (gt LibInt.intR (m + 1 + 1) u)).map (fun a => a - c')) = ε ∧
        UnitCirc2.OneHot (((L (m + 1 + 1)).map (gt LibInt.intR (m + 1 + 1) u)).map (fun a => a - c')) := by
  obtain ⟨u, hu⟩ := RootsW.roots_w J M k' _ m hpr hk hPn z hz hzl W hW
  refine ⟨u, hu, ?_⟩
  exact UStep.u_root (m + 1) hℓ (Int.ofNat (M + 1)) _ (fun h => Nat.noConfusion (Int.ofNat.inj h)) W u hu hX

end StickCond

#print axioms StickCond.stick_cond
