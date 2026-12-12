/-
  lang/GaussNormN — T49, cycle 603: **the norm of a Gauss sum of any order**, coefficientwise in E[C_p]:
  for multiplicative ψ : 𝔽_p → E with ψ(1) = 1, ψ(0) = 0, Σψ = 0, and ψ' = ψ ∘ ι (ι(x) = x^(p−2), the inverse),
    (G_ψ · G_ψ')(c) = ψ'(−1) · (p·δ_(c,0) − 1),   i.e.  G_ψ G_ψ̄ = ψ̄(−1)·(p ζ⁰ − N).
  (CharSumGen.conv_D, D_ne, D_zero; the cubic and quartic cases are JacobiNorm.gg and its quartic analogue.)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CharSumGen

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

theorem gauss_norm (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (c : Zp (j + 1 + 1)) :
    gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ψ) (Gv j (fun x => ψ (iv j x)))) c =
      E.mul (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) (gt E (j + 1 + 1) (Xv E j) c) := by
  have hm' : ∀ x y, (fun x => ψ (iv j x)) ((ring (j + 1 + 1)).mul x y) = E.mul ((fun x => ψ (iv j x)) x) ((fun x => ψ (iv j x)) y) :=
    fun x y => by show ψ (iv j ((ring (j + 1 + 1)).mul x y)) = _; rw [iv_mulmul, hm]
  rw [conv_D E j ψ _ hm' c, gt_X]
  by_cases hc : c = (ring (j + 1 + 1)).zero
  · rw [hc]
    have e : sumK E (fun b => E.mul (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero b)) (ψ (iv j b))) (LL j) =
        sumK E (fun b => E.mul (ψ b) (ψ (iv j b))) (LL j) := sumK_ext E _ _ (fun b => by rw [(ring (j + 1 + 1)).zero_add]) _
    show E.mul _ (sumK E (fun b => E.mul (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero b)) (ψ (iv j b))) (LL j)) = _
    rw [e, D_zero E j hpr ψ hm h1 h0]
    unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
  · show E.mul _ (sumK E (fun b => E.mul (ψ ((ring (j + 1 + 1)).add c b)) (ψ (iv j b))) (LL j)) = _
    rw [D_ne E j hpr ψ hm h1 h0 hs c hc]
    unfold delta; rw [ite_neg' _ _ hc]; lib_ring

end CharSumGen

#print axioms CharSumGen.gauss_norm
