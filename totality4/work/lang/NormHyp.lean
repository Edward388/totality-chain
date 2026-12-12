/-
  lang/NormHyp — T49 (O3') norm side, B: **N(α) ≡ p·1 (mod N) ⇒ (B·B̄)(b) = p^k·[b = 0] + s** for B the paired
  Stickelberger product (BBNorm.bb_norm, NsmCoef). This is hypothesis hB of WWbar.ww.
  (T55: the norm is taken modulo N; the exact group-ring equation N(α) = p·1 forces ε(α)^(ℓ−1) = p for the
  augmentation ε and has no solution.)
    modn_mul2, modn_pow   congruence mod N is preserved by products and powers
    norm_hyp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.BBNorm
import lang.NsmCoef
import lang.ModN

namespace NormHyp

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing ModN

theorem modn_mul2 (m : Nat) (u u' v v' : V Int (m + 1)) (hu : ModN m u u') (hv : ModN m v v') :
    ModN m (gmul LibInt.intR m u v) (gmul LibInt.intR m u' v') := by
  have h1 := modn_mul m u u' v hu
  have h2 := modn_mul m v v' u' hv
  rw [gm_comm LibInt.intR m v u', gm_comm LibInt.intR m v' u'] at h2
  exact modn_trans m _ _ _ h1 h2

theorem modn_pow (m : Nat) (u u' : V Int (m + 1)) (h : ModN m u u') :
    ∀ k, ModN m (Frobenius.pw (gring LibInt.intR m) u k) (Frobenius.pw (gring LibInt.intR m) u' k)
  | 0 => modn_refl m _
  | k + 1 => modn_mul2 m _ _ _ _ (modn_pow m u u' h k) h

theorem norm_hyp (m : Nat) (α : V Int (m + 1)) (iv : Zp m → Zp m) (k p : Nat) (qs : List (Zp m × Nat × Nat))
    (hs : StickBB.Sums m k qs)
    (hN : ModN m (NormEval.nrm m α (PairNorm.flat m (BBNorm.conv m iv qs)))
      (Frobenius.nsm (gring LibInt.intR m) p (gring LibInt.intR m).one)) :
    ∃ s, ∀ b, gt LibInt.intR m (gmul LibInt.intR m (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α qs))
        (StickBB.J m (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α qs)))) b
      = LibRing.pw LibInt.intR (Int.ofNat p) k * delta LibInt.intR b (ring m).zero + s := by
  have h := BBNorm.bb_norm m α iv k qs hs
  obtain ⟨s, hsb⟩ := modn_pow m _ _ hN k
  refine ⟨s, fun b => ?_⟩
  show gt LibInt.intR m ((gring LibInt.intR m).mul _ _) b = _
  rw [h, hsb b, NsmCoef.gt_npw m (Int.ofNat p) _ (fun y => NsmCoef.gt_nsm m p y) k b]

end NormHyp

#print axioms NormHyp.modn_mul2
#print axioms NormHyp.modn_pow
#print axioms NormHyp.norm_hyp
