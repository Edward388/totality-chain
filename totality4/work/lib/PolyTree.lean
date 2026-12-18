/-
  lib/PolyTree.lean — T46 shared library: adaptive bisection certificates. A certificate is a binary tree of split
  points; each leaf carries a cell test, and soundness needs only the totality of the order.
    BTree, holds     trees of split points; holds C t l h: C on every leaf cell of t over [l, h]
    tree_cover       (C l h ⇒ P on [l, h]) and holds C t l h  ⇒  P on [l, h]
    XTree, holds2, tree_cover2   two variables: a tree in x whose leaves carry trees in y
    ccell, ccell_ok, tchk, tchk_sound   over Q: leaf test = Taylor-shift sign-split test of lib/PolyShift
    ex_tree          x^2 − x + 1/2 ≥ 0 on [0, 1] (one split at 1/2; checked by rfl)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyShift

namespace LibPolyTree
open DetChain YMChain

inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- C holds on every leaf cell. -/
def holds (C : R → R → Prop) : BTree R → R → R → Prop
  | BTree.leaf, l, h => C l h
  | BTree.node m L Rt, l, h => And (holds C L l m) (holds C Rt m h)

/-- **Tree cover.** -/
theorem tree_cover (C : R → R → Prop) (P : R → Prop) (hC : ∀ l h, C l h → ∀ x, O.le l x → O.le x h → P x) :
    ∀ t l h, holds C t l h → ∀ x, O.le l x → O.le x h → P x
  | BTree.leaf, l, h, hh, x, h0, h1 => hC l h hh x h0 h1
  | BTree.node m L Rt, l, h, ⟨hL, hR⟩, x, h0, h1 =>
    match O.le_total x m with
    | Or.inl hx => tree_cover C P hC L l m hL x h0 hx
    | Or.inr hx => tree_cover C P hC Rt m h hR x hx h1

/-- two variables: leaves of the x-tree carry y-trees. -/
inductive XTree (α : Type) where
  | leaf : BTree α → XTree α
  | node : α → XTree α → XTree α → XTree α

def holds2 (C : R → R → R → R → Prop) : XTree R → R → R → R → R → Prop
  | XTree.leaf ty, l, h, l2, h2 => holds (fun a b => C l h a b) ty l2 h2
  | XTree.node m L Rt, l, h, l2, h2 => And (holds2 C L l m l2 h2) (holds2 C Rt m h l2 h2)

/-- **Tree cover in two variables.** -/
theorem tree_cover2 (C : R → R → R → R → Prop) (P : R → R → Prop)
    (hC : ∀ l h l2 h2, C l h l2 h2 → ∀ x y, O.le l x → O.le x h → O.le l2 y → O.le y h2 → P x y) :
    ∀ t l h l2 h2, holds2 C t l h l2 h2 → ∀ x y, O.le l x → O.le x h → O.le l2 y → O.le y h2 → P x y
  | XTree.leaf ty, l, h, l2, h2, hh, x, y, h0, h1, k0, k1 =>
    tree_cover K O (fun a b => C l h a b) (P x) (fun a b hab y ha hb => hC l h a b hab x y h0 h1 ha hb) ty l2 h2 hh y k0 k1
  | XTree.node m L Rt, l, h, l2, h2, ⟨hL, hR⟩, x, y, h0, h1, k0, k1 =>
    match O.le_total x m with
    | Or.inl hx => tree_cover2 C P hC L l m l2 h2 hL x y h0 hx k0 k1
    | Or.inr hx => tree_cover2 C P hC Rt m h l2 h2 hR x y hx h1 k0 k1
end

open LibRat LibRatORing LibLDLCheck LibPolyCells LibPolyShift

/-- Taylor-shift test of p on [l, h]. -/
def ccell (p : List Q) (l h : Q) : Bool :=
  allnn (posL (shift ratR l p)) && allnn (negL (shift ratR l p)) &&
    nnQ (ratR.add (ev ratR (posL (shift ratR l p)) ratR.zero) (ratR.neg (ev ratR (negL (shift ratR l p)) (ratR.add h (ratR.neg l)))))

theorem ccell_ok (p : List Q) (l h : Q) (hc : ccell p l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le ratR.zero (ev ratR p x) := fun x h0 h1 =>
  ratO.le_trans _ _ _ (nnQ_sound _ (andr _ _ hc))
    (cell_shift ratR ratO p _ _ l h x (fun u => split_ev u _)
      (allnn_sound _ (andl _ _ (andl _ _ hc))) (allnn_sound _ (andr _ _ (andl _ _ hc))) h0 h1)

/-- the tree test. -/
def tchk (p : List Q) : BTree Q → Q → Q → Bool
  | BTree.leaf, l, h => ccell p l h
  | BTree.node m L Rt, l, h => tchk p L l m && tchk p Rt m h

theorem tchk_holds (p : List Q) : ∀ t l h, tchk p t l h = true → holds (fun a b => ccell p a b = true) t l h
  | BTree.leaf, _, _, hc => hc
  | BTree.node m L Rt, l, h, hc => ⟨tchk_holds p L l m (andl _ _ hc), tchk_holds p Rt m h (andr _ _ hc)⟩

/-- **Adaptive certificate over Q.** -/
theorem tchk_sound (p : List Q) (t : BTree Q) (l h : Q) (hc : tchk p t l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le ratR.zero (ev ratR p x) :=
  tree_cover ratR ratO _ _ (fun a b hab => ccell_ok p a b hab) t l h (tchk_holds p t l h hc)

/-- **Example: x^2 − x + 1/2 ≥ 0 on [0, 1].** -/
theorem ex_tree : ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one →
    ratO.le ratR.zero (ev ratR [mkQ 1 1, mkQ (-1) 0, ratR.one] x) :=
  tchk_sound _ (BTree.node (mkQ 1 1) BTree.leaf BTree.leaf) _ _ rfl

end LibPolyTree

#print axioms LibPolyTree.tree_cover
#print axioms LibPolyTree.tree_cover2
#print axioms LibPolyTree.ccell_ok
#print axioms LibPolyTree.tchk_holds
#print axioms LibPolyTree.tchk_sound
#print axioms LibPolyTree.ex_tree
