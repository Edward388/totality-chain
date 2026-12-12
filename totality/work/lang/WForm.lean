/-
  lang/WForm — T49 (O3') (2): **coefficients constant mod (M+1) ⇒ W = (M+1)·u + s·N** in ℤ[C_ℓ].
    w_form   castZ W(j) = castZ W(ℓ−1) in ℤ/(M+1) for all j ⇒ ∃ u, W(b) = (M+1)·u(b) + W(ℓ−1) for every b
             (CastConst.cast_eq at each j, FinChoice.fin_choice to assemble u, no choice axiom)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.CastConst
import lang.FinChoice
import lang.GroupRing

namespace WForm

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing LibRing

theorem w_form (m M : Nat) (W : V Int (m + 1))
    (h : ∀ j, j < m + 1 → castZ (ring M) (gt LibInt.intR m W (mk m j)) = castZ (ring M) (gt LibInt.intR m W (mk m m))) :
    ∃ u : V Int (m + 1), ∀ b, gt LibInt.intR m W b = Int.ofNat (M + 1) * gt LibInt.intR m u b + gt LibInt.intR m W (mk m m) := by
  obtain ⟨g, hg⟩ := FinChoice.fin_choice
    (fun j q => gt LibInt.intR m W (mk m j) = gt LibInt.intR m W (mk m m) + Int.ofNat (M + 1) * q) 0 (m + 1)
    (fun j hj => CastConst.cast_eq M _ _ (h j hj))
  refine ⟨tb m (fun b => g b.val), fun b => ?_⟩
  rw [gt_tb]
  have hb := hg b.val b.property
  rw [mk_val m b] at hb
  rw [hb]
  lib_int

end WForm

#print axioms WForm.w_form
