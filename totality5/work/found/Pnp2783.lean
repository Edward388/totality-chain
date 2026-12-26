/-
  T330 piece 2783. found/Pnp2783 -- H67 path (i), piece K6f-21f: the final decision is PrefL with the empty prefix.
  With the empty prefix and k = L, PrefL on the honest input for the pairs of Q asks whether some witness string of
  length L codes a good circuit right on Q (dec_iff, from pref_iff). For Q = ps ++ [fill] this is false whenever at
  most one witness circuit is right on ps and every circuit of size L errs on pts (cons_no): the only candidate V0
  is caught by its own fill point firstD f V0 d pts. Together with good_setW1 (Pnp2758) and the copy of a size-s0
  circuit among the witness strings this is the gap decision of the circuit (the yes side is the next piece).
    * xor_eq, rightAll_mem, mem_one, rightAll_app, mem_mapA, one_eq, rw_mem, rw_good, dec_iff, cons_no.
  CIC dependence: none.
-/
import found.Pnp2781
namespace Found.Pnp2783
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp2512 (NG)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2665 (RW toV goodB)
open Found.Pnp2673 (pairsOf)
open Found.Pnp2759 (Ext)
open Found.Pnp2760 (QW)
open Found.Pnp2761 (PrefL pIn)

theorem xor_eq (a b : Bool) (h : (!(xor a b)) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem rightAll_mem (f : List Bool -> Bool) (V : Prod (List NG) Nat) :
    forall ys : List (List Bool), rightAll f ys V = true -> forall y, List.Mem y ys -> votes y V = f y
  | [], _, _, hy => nomatch hy
  | z :: zs, h, y, hy => by
    have h' : ((!(xor (votes z V) (f z))) && rightAll f zs V) = true := h
    cases hy with
    | head => exact xor_eq _ _ (Found.Pnp2665.and_l h')
    | tail _ hy' => exact rightAll_mem f V zs (Found.Pnp2665.and_r h') y hy'

theorem rightAll_app (f : List Bool -> Bool) (V : Prod (List NG) Nat) (a b : List (List Bool))
    (h : rightAll f (a ++ b) V = true) : rightAll f a V = true :=
  Found.Pnp2662.rightAll_of f V a (fun y hy => rightAll_mem f V (a ++ b) h y (Found.Pnp2640.mem_app_l y a b hy))

theorem mem_mapA {A B : Type} (h : A -> B) (a : A) : forall l : List A, List.Mem a l -> List.Mem (h a) (l.map h)
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ m => .tail _ (mem_mapA h a l m)

theorem mem_one {A : Type} (a c : A) (h : List.Mem a [c]) : a = c := by
  cases h with
  | head => rfl
  | tail _ h' => exact nomatch h'

theorem one_eq {A : Type} (a b : A) : forall l : List A, l.length ≤ 1 -> List.Mem a l -> List.Mem b l -> a = b
  | [], _, ha, _ => nomatch ha
  | [c], _, ha, hb => (mem_one a c ha).trans (mem_one b c hb).symm
  | _ :: _ :: _, hl, _, _ => absurd (Nat.le_of_succ_le_succ hl) (Nat.not_succ_le_zero _)

theorem rw_mem (n L : Nat) (v : List Bool) (hv : v.length = L) (hg : goodB n L (toV L v) = true) :
    List.Mem (toV L v) (RW n L L) :=
  mem_mapA (toV L) v _ (Found.Pnp2607.filt_mem _ _ v (Found.Pnp2668.mem_allBits L v hv) hg)

theorem rw_good (n L : Nat) (V : Prod (List NG) Nat) (hV : List.Mem V (RW n L L)) : GoodR (n + 1) L V := by
  obtain ⟨w, hw, e⟩ := Found.Pnp2722.mem_map_inv (toV L) _ V hV
  rw [<- e]
  exact Found.Pnp2665.goodB_ok n L _ (Found.Pnp2607.mem_filt _ _ w hw).2

/-- **The final decision: PrefL with the empty prefix.** -/
theorem dec_iff (n L : Nat) (f : List Bool -> Bool) (Q : List (List Bool)) :
    PrefL (pIn n L (enc (tr (pairsOf f Q).length) (Found.Pnp2629.pchain (pairsOf f Q))) [] L) = true <->
      Ext L (QW n L f Q) [] :=
  Found.Pnp2761.pref_iff n L f Q [] L (Nat.zero_add L)

/-- **The no side: at most one candidate on ps, caught by its fill point.** -/
theorem cons_no (n L : Nat) (f : List Bool -> Bool) (ps pts : List (List Bool)) (d : List Bool) (V0 : Prod (List NG) Nat)
    (hl : (filt (rightAll f ps) (RW n L L)).length ≤ 1)
    (hV0 : List.Mem V0 (filt (rightAll f ps) (RW n L L)) \/ filt (rightAll f ps) (RW n L L) = [])
    (hno2 : forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    Not (Ext L (QW n L f (ps ++ [Found.Pnp2640.firstD f V0 d pts])) []) := by
  intro ⟨v, hvl, hg, hr⟩
  have hvl' : v.length = L := hvl
  have hm : List.Mem (toV L v) (RW n L L) := rw_mem n L v hvl' hg
  have hf : List.Mem (toV L v) (filt (rightAll f ps) (RW n L L)) :=
    Found.Pnp2607.filt_mem _ _ _ hm (rightAll_app f _ ps _ hr)
  have e : V0 = toV L v := by
    cases hV0 with
    | inl h0 => exact one_eq V0 (toV L v) _ hl h0 hf
    | inr h0 => rw [h0] at hf; exact nomatch hf
  have hok := Found.Pnp2640.firstD_ok f V0 d pts (hno2 V0 (by rw [e]; exact rw_good n L _ hm))
  apply hok.2
  rw [e]
  rw [e] at hr
  exact rightAll_mem f _ _ hr _ (Found.Pnp2640.mem_app_r _ ps _ (.head _))

end Found.Pnp2783

#print axioms Found.Pnp2783.xor_eq
#print axioms Found.Pnp2783.rightAll_mem
#print axioms Found.Pnp2783.rightAll_app
#print axioms Found.Pnp2783.mem_mapA
#print axioms Found.Pnp2783.mem_one
#print axioms Found.Pnp2783.one_eq
#print axioms Found.Pnp2783.rw_mem
#print axioms Found.Pnp2783.rw_good
#print axioms Found.Pnp2783.dec_iff
#print axioms Found.Pnp2783.cons_no
