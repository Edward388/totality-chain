/-
  lang/PDRelG — SC_MAP step S4d: the graded relative homology of a pair (X, Y) as an object of lang/FiveLemF (relG),
  the model forced by lang/PDTopGr (in the ungraded lang/PDRel.rel the top class of (Δ, ∂Δ) is a boundary). Cycles
  and boundaries are lang/PDTopGr.ZG and BdG: a chain of degree m sees only the words of X with m + 1 letters
  (onLen), the boundary chain G only those with m + 2 letters. Since onLen X n ⊆ X (onLen_sub), graded cycles and
  boundaries are ungraded ones (zg_rel, bdg_rel), and the graded top cycle of (Δ, ∂Δ) gives a nonzero class
  (top_class: it is a cycle, and a boundary only if 1 = 0).
    onLen_sub, relG, zg_rel, bdg_rel, top_class
  Lean 4 core plus lang/PDTopGr; proofs by hand (lib_ring), no axioms.
-/
import lang.PDTopGr
import lib.RingTac

namespace PDRelG

open DetChain LibRing SimpCob MVGlue FiveLemF PDLoc PDRel PDTopCyc PDTopGr

theorem onLen_sub (X : List Nat → Bool) (n : Nat) (σ : List Nat) (h : onLen X n σ = true) : X σ = true :=
  PDBall.and_l' _ _ h

section
variable {R : Type} (K : CRing R)

/-- **graded relative homology of the pair (X, Y) in degree m.** -/
def relG (X Y : List Nat → Bool) (m : Nat) : SQ K (List Nat → R) where
  Z := ZG K X Y m
  Bd := BdG K X Y m
  zadd := fun a b ha hb => ⟨⟨lin_add K a b ha.1.1 hb.1.1, loc_add K (onLen X (m + 1)) a b ha.1.2 hb.1.2⟩,
    loc_add K Y (fun θ => a (cob K m θ)) (fun θ => b (cob K m θ)) ha.2 hb.2⟩
  zneg := fun a ha => ⟨⟨lin_neg K a ha.1.1, loc_neg K (onLen X (m + 1)) a ha.1.2⟩,
    loc_neg K Y (fun θ => a (cob K m θ)) ha.2⟩
  badd := fun a b ha hb => by
    obtain ⟨la, G, lG, hG⟩ := ha
    obtain ⟨lb, H, lH, hH⟩ := hb
    exact ⟨⟨lin_add K a b la.1 lb.1, loc_add K (onLen X (m + 1)) a b la.2 lb.2⟩, fun ψ => K.add (G ψ) (H ψ),
      ⟨lin_add K G H lG.1 lH.1, loc_add K (onLen X (m + 2)) G H lG.2 lH.2⟩,
      loc_ext Y _ _ (fun ψ => by
        show K.add (K.add (a ψ) (K.neg (G (cob K (m + 1) ψ)))) (K.add (b ψ) (K.neg (H (cob K (m + 1) ψ))))
          = K.add (K.add (a ψ) (b ψ)) (K.neg (K.add (G (cob K (m + 1) ψ)) (H (cob K (m + 1) ψ))))
        lib_ring) (loc_add K Y _ _ hG hH)⟩
  bneg := fun a ha => by
    obtain ⟨la, G, lG, hG⟩ := ha
    exact ⟨⟨lin_neg K a la.1, loc_neg K (onLen X (m + 1)) a la.2⟩, fun ψ => K.neg (G ψ),
      ⟨lin_neg K G lG.1, loc_neg K (onLen X (m + 2)) G lG.2⟩,
      loc_ext Y _ _ (fun ψ => by
        show K.neg (K.add (a ψ) (K.neg (G (cob K (m + 1) ψ)))) = K.add (K.neg (a ψ)) (K.neg (K.neg (G (cob K (m + 1) ψ))))
        lib_ring) (loc_neg K Y _ hG)⟩
  bext := fun a b h ha => by
    obtain ⟨la, G, lG, hG⟩ := ha
    exact ⟨⟨lin_ext K a b h la.1, loc_ext (onLen X (m + 1)) a b h la.2⟩, G, lG, loc_ext Y _ _ (fun ψ => by
      show K.add (a ψ) (K.neg (G (cob K (m + 1) ψ))) = K.add (b ψ) (K.neg (G (cob K (m + 1) ψ)))
      rw [h ψ]) hG⟩

/-- **graded cycles are ungraded cycles.** -/
theorem zg_rel (X Y : List Nat → Bool) (m : Nat) (F : (List Nat → R) → R) (h : ZG K X Y m F) :
    (rel K X Y m).Z F :=
  ⟨⟨h.1.1, loc_mono X (onLen X (m + 1)) (onLen_sub X (m + 1)) F h.1.2⟩, h.2⟩

/-- **graded boundaries are ungraded boundaries.** -/
theorem bdg_rel (X Y : List Nat → Bool) (m : Nat) (F : (List Nat → R) → R) (h : BdG K X Y m F) :
    (rel K X Y m).Bd F := by
  obtain ⟨lF, G, lG, hG⟩ := h
  exact ⟨⟨lF.1, loc_mono X (onLen X (m + 1)) (onLen_sub X (m + 1)) F lF.2⟩, G,
    ⟨lG.1, loc_mono X (onLen X (m + 2)) (onLen_sub X (m + 2)) G lG.2⟩, hG⟩

/-- **the graded top class of (X, short X (m + 1)) is a cycle, and a boundary only if 1 = 0.** -/
theorem top_class (X : List Nat → Bool) (cX : Closed X) (τ : List Nat) (m : Nat) (hτ : X τ = true)
    (hl : τ.length = m + 1) (hX : ∀ σ, X σ = true → Nat.beq σ.length (m + 2) = false) :
    (relG K X (short X (m + 1)) m).Z (evW τ) ∧ ((relG K X (short X (m + 1)) m).Bd (evW τ) → K.one = K.zero) :=
  ⟨top_cycG K X cX τ m hτ hl, top_not_bdG K X τ m hl hX⟩

end

end PDRelG

#print axioms PDRelG.onLen_sub
#print axioms PDRelG.relG
#print axioms PDRelG.zg_rel
#print axioms PDRelG.bdg_rel
#print axioms PDRelG.top_class
