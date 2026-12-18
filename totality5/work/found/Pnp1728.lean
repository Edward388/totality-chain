/-
  T330 piece 1728. found/Pnp1728 -- the honest cover pass (route (a)-2, PNP_MAP note 91 progress 377,
  completeness step H6w-3): the cover pass reads the block number fields of the items as the entries
  ent (stride W + rI) of the item list. When entry i is bitsW W (nthN l i + 1), the predecessor nthN l i
  of every item node is a J entry or another item node (predecessor closure), and every set claim cell
  of an item node names a J entry or an item node, the cover reject reason CWhy (Pnp1646) is false for
  every entry (no_cwhy_hon, through no_cwhy of Pnp1650 and incB_comp of Pnp1378).

  NodeIn, no_cwhy_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1650
import found.Pnp1726
import found.Pnp1378

namespace Found.Pnp1728

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1454 (ent)
open Found.Pnp1726 (nthN)

/-- A node value is a J entry or an item node. -/
def NodeIn (xs : List (List Bool)) (k : Nat) (pj : List Bool) (W nJ : Nat) (l : List Nat) (v : Nat) : Prop :=
  (Exists fun e => e < nJ /\ binV (ent xs k (binV pj) W 0 e) = v) \/
  (Exists fun i => i < l.length /\ nthN l i + 1 = v)

theorem no_cwhy_hon (xs : List (List Bool)) (k W rI Wc nJ m : Nat) (pj qs : List Bool) (ps : Nat -> List Bool)
    (l : List Nat)
    (hE : forall i, i < l.length -> ent xs k (binV qs) W rI i = bitsW W (nthN l i + 1))
    (hW : forall i, i < l.length -> nthN l i + 1 < pw 2 W)
    (hP : forall i, i < l.length -> NodeIn xs k pj W nJ l (nthN l i))
    (hC : forall i, i < l.length -> forall d, d < m -> Exists fun b => Exists fun u =>
      rdL xs k (binV (rA (ps d) (bitsW W (nthN l i + 1)))) Wc [] = b :: u /\ (b = true -> NodeIn xs k pj W nJ l (binV u))) :
    forall i, i < l.length ->
      Not (Found.Pnp1646.CWhy xs k W rI Wc nJ l.length m pj qs ps (ent xs k (binV qs) W rI i)) := by
  intro i hi
  have bE : forall i', i' < l.length -> binV (ent xs k (binV qs) W rI i') = nthN l i' + 1 := fun i' h' => by
    rw [hE i' h']; exact Found.Pnp1385.binV_bitsW W _ (hW i' h')
  have lenE : (ent xs k (binV qs) W rI i).length = W := Found.Pnp1339.len_rdL xs k _ W
  apply Found.Pnp1650.no_cwhy xs k W rI Wc nJ l.length m pj qs ps
  · cases hP i hi with
    | inl a =>
      obtain ⟨e, he, ev⟩ := a
      refine Or.inr (Or.inl ⟨e, he, Found.Pnp1378.incB_comp _ _
        (lenE.trans (Found.Pnp1339.len_rdL xs k _ W).symm) ?_⟩)
      rw [bE i hi, ev]
    | inr a =>
      obtain ⟨i', hi', ev⟩ := a
      refine Or.inr (Or.inr ⟨i', hi', Found.Pnp1378.incB_comp _ _
        (lenE.trans (Found.Pnp1339.len_rdL xs k _ W).symm) ?_⟩)
      rw [bE i hi, bE i' hi', ev]
  · intro d hd
    obtain ⟨b, u, eu, hb⟩ := hC i hi d hd
    refine ⟨b, u, by rw [hE i hi]; exact eu, fun bt => ?_⟩
    cases hb bt with
    | inl a => exact Or.inl a
    | inr a =>
      obtain ⟨i', hi', ev⟩ := a
      exact Or.inr ⟨i', hi', by rw [bE i' hi']; exact ev⟩

end Found.Pnp1728

#print axioms Found.Pnp1728.no_cwhy_hon
