/-
  T330 piece 2082. found/Pnp2082 -- the closure hypotheses from the cone without its root (route (a)-2,
  concrete checker H10 step (v), PNP_MAP note 91 progress 702): the lemmas of Pnp1732 for the item node
  list predL (cX pr J j) (Pnp2081) in place of predL (coneL pr J j). They need no hypothesis on the root:
  the entries of cX are off J by construction, and the claims of the root itself are covered by cX_root,
  so cX_hC takes a block that is in cX or is the root.

  cX_posA, nth_cX, node_inX, cX_hP, cX_hC, cX_hJ, cX_le, cX_nth.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2081

namespace Found.Pnp2082

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1454 (ent)
open Found.Pnp1726 (nthN)
open Found.Pnp1728 (NodeIn)
open Found.Pnp1731 (predL AllPos)
open Found.Pnp1732 (JRep)
open Found.Pnp2081 (cX)

section
variable (xs : List (List Bool)) (k : Nat) (pj : List Bool) (W nJ : Nat) (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat)
  (hpr : forall j i, i ∈ pr j -> i < j) (h0 : J 0 = true)

include hpr h0 in
theorem cX_posA : AllPos (cX pr J j) :=
  Found.Pnp1732.pos_of _ (fun x hx => Found.Pnp2081.cX_pos pr J j hpr h0 x hx)

include hpr h0 in
theorem nth_cX (i : Nat) (hi : i < (predL (cX pr J j)).length) :
    nthN (predL (cX pr J j)) i + 1 = nthN (cX pr J j) i /\ i < (cX pr J j).length := by
  rw [Found.Pnp1731.len_predL] at hi
  exact ⟨Found.Pnp1731.nth_predL _ i (cX_posA pr J j hpr h0) hi, hi⟩

include hpr h0 in
theorem node_inX (hR : JRep xs k pj W nJ J) (u : Nat) (h : J u = true \/ u ∈ cX pr J j) :
    NodeIn xs k pj W nJ (predL (cX pr J j)) u := by
  cases h with
  | inl a => exact Or.inl (hR.1 u a)
  | inr a =>
    obtain ⟨i, hi, e⟩ := Found.Pnp1732.idx_of_mem u _ a
    have hi' : i < (predL (cX pr J j)).length := by rw [Found.Pnp1731.len_predL]; exact hi
    exact Or.inr ⟨i, hi', (nth_cX pr J j hpr h0 i hi').1.trans e⟩

include hpr h0 in
theorem cX_hP (hR : JRep xs k pj W nJ J) (hp1 : forall w, w ∈ pr (w + 1)) (i : Nat)
    (hi : i < (predL (cX pr J j)).length) :
    NodeIn xs k pj W nJ (predL (cX pr J j)) (nthN (predL (cX pr J j)) i) := by
  obtain ⟨e, hi2⟩ := nth_cX pr J j hpr h0 i hi
  have m := Found.Pnp1732.nth_mem _ i hi2
  have q := hp1 (nthN (predL (cX pr J j)) i)
  rw [e] at q
  exact node_inX xs k pj W nJ pr J j hpr h0 hR _ (Found.Pnp2081.cX_closed pr J j hpr _ m _ q)

include hpr h0 in
theorem cX_hC (hR : JRep xs k pj W nJ J) (v : Nat) (hv : v ∈ cX pr J j \/ v = j) (u : List Bool)
    (hu : binV u ∈ pr v) : NodeIn xs k pj W nJ (predL (cX pr J j)) (binV u) := by
  cases hv with
  | inl a => exact node_inX xs k pj W nJ pr J j hpr h0 hR _ (Found.Pnp2081.cX_closed pr J j hpr v a _ hu)
  | inr a =>
    rw [a] at hu
    exact node_inX xs k pj W nJ pr J j hpr h0 hR _ (Found.Pnp2081.cX_root pr J j hpr _ hu)

include hpr h0 in
theorem cX_hJ (hR : JRep xs k pj W nJ J) (i : Nat) (hi : i < (predL (cX pr J j)).length) (e : Nat) (he : e < nJ) :
    binV (ent xs k (binV pj) W 0 e) ≠ nthN (predL (cX pr J j)) i + 1 := by
  intro eq
  obtain ⟨n1, hi2⟩ := nth_cX pr J j hpr h0 i hi
  have t := hR.2 e he
  rw [eq, n1, Found.Pnp2081.cX_off pr J j hpr _ (Found.Pnp1732.nth_mem _ i hi2)] at t
  exact Bool.noConfusion t
end

theorem cX_le (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (x : Nat) (hx : x ∈ cX pr J j) : x <= j :=
  Found.Pnp2075.cone_le pr (Found.Pnp2081.offR J j) j hpr x (Found.Pnp2081.mem_rmv j x _ hx).1

theorem cX_nth (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j) (i : Nat) :
    nthN (predL (cX pr J j)) i <= j :=
  Found.Pnp2075.nth_le_of j _ (Found.Pnp2075.predL_le j _ (cX_le pr J j hpr)) i

end Found.Pnp2082

#print axioms Found.Pnp2082.cX_posA
#print axioms Found.Pnp2082.nth_cX
#print axioms Found.Pnp2082.node_inX
#print axioms Found.Pnp2082.cX_hP
#print axioms Found.Pnp2082.cX_hC
#print axioms Found.Pnp2082.cX_hJ
#print axioms Found.Pnp2082.cX_le
#print axioms Found.Pnp2082.cX_nth
