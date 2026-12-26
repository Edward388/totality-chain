/-
  T330 piece 2673. found/Pnp2673 -- H67 path (i), piece K6d-13h: the test for one block is computed and accepts
  exactly the codes of CdW.
  For the counter's question with C = CdW n L L f (ps, y) (Pnp2665), the verifier must accept a block w exactly when w
  is a code of C. The input carries 1^(n+1), 1^L and the pairs (z, f z) for z in ps ++ [y] (pairsOf). The block test
  pB is the AND of three bits (andL_gen): the gate list of w is well formed (Pnp2672.goodF), |w| = L, and the circuit of
  w agrees with every pair (Pnp2629.walkA). pB_iff: its first bit is true exactly when InL w (CdW n L L f (ps, y)); and
  pB is computed on every string from computed inputs (cf_pB).
    * andL_gen, rdW_bit, bitv_tr, pairsOf, agree_right, InL_filt_of, InL_filt_inv, mem_InL, pB, pB_bit, pB_iff, cf_pB.
  CIC dependence: none.
-/
import found.Pnp2672
import found.Pnp2629
namespace Found.Pnp2673
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp238 (readUn)
open Found.Pnp679 (rdW)
open Found.Owf1 (beqL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp1049 (T)
open Found.Pnp2512 (NG runN)
open Found.Pnp2600 (votes)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2665 (toV goodB CdW)
open Found.Pnp2672 (andL goodF)
open Found.Pnp2629 (walkA pchain evB)

theorem andL_gen (a b : List Bool) : andL a b = [rdW a 0 && rdW b 0] := by
  unfold andL
  cases rdW a 0 <;> cases rdW b 0 <;> rfl

theorem rdW_bit (v : Bool) : rdW [v] 0 = v := rfl

theorem bitv_tr (b : Bool) : rdW (tr (bitv b)) 0 = b := by cases b <;> rfl

def pairsOf (f : List Bool -> Bool) (ys : List (List Bool)) : List (Prod (List Bool) Bool) := ys.map (fun y => (y, f y))

theorem nx (a b : Bool) : (!(xor a b)) = true <-> a = b := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem agree_right (f : List Bool -> Bool) (w : List Bool) : forall ys : List (List Bool),
    (forall p, List.Mem p (pairsOf f ys) -> evB (enc p.1 w) = p.2) <-> rightAll f ys (toV w.length w) = true
  | [] => ⟨fun _ => rfl, fun _ _ h => (nomatch h)⟩
  | y :: ys => by
    have hv : evB (enc y w) = votes y (toV w.length w) := Found.Pnp2629.evB_val y w
    show (forall p, List.Mem p ((y, f y) :: pairsOf f ys) -> evB (enc p.1 w) = p.2) <->
      ((!(xor (votes y (toV w.length w)) (f y))) && rightAll f ys (toV w.length w)) = true
    constructor
    · intro h
      have h1 : votes y (toV w.length w) = f y := by rw [<- hv]; exact h (y, f y) (.head _)
      have h2 := (agree_right f w ys).mp (fun p hp => h p (.tail _ hp))
      rw [h1, h2]
      cases f y <;> rfl
    · intro h
      have hb : (!(xor (votes y (toV w.length w)) (f y))) = true := Found.Pnp2665.and_l h
      have hr := (agree_right f w ys).mpr (Found.Pnp2665.and_r h)
      intro p hp
      cases hp with
      | head => rw [hv]; exact (nx _ _).mp hb
      | tail _ hp' => exact hr p hp'

theorem InL_filt_of (p : List Bool -> Bool) (w : List Bool) (hp : p w = true) : forall l : List (List Bool), InL w l -> InL w (filt p l)
  | [], h => h
  | a :: l, h => by
    show InL w (cond (p a) (a :: filt p l) (filt p l))
    cases h with
    | inl e => rw [<- e, hp]; exact Or.inl rfl
    | inr h2 =>
      cases p a
      · exact InL_filt_of p w hp l h2
      · exact Or.inr (InL_filt_of p w hp l h2)

theorem InL_filt_inv (p : List Bool -> Bool) (w : List Bool) : forall l : List (List Bool), InL w (filt p l) -> p w = true /\ InL w l
  | [], h => nomatch h
  | a :: l, h => by
    have h' : InL w (cond (p a) (a :: filt p l) (filt p l)) := h
    cases ep : p a with
    | false => rw [ep] at h'; exact ⟨(InL_filt_inv p w l h').1, Or.inr (InL_filt_inv p w l h').2⟩
    | true =>
      rw [ep] at h'
      cases h' with
      | inl e => rw [e]; exact ⟨ep, Or.inl rfl⟩
      | inr h2 => exact ⟨(InL_filt_inv p w l h2).1, Or.inr (InL_filt_inv p w l h2).2⟩

theorem mem_InL (w : List Bool) : forall l : List (List Bool), List.Mem w l -> InL w l
  | _ :: _, .head _ => Or.inl rfl
  | _ :: l, .tail _ h => Or.inr (mem_InL w l h)

/-- The test for one block w: well formed, of length L, and right on every pair. -/
def pB (N1 Lt Q w : List Bool) : List Bool :=
  andL (andL (goodF (enc N1 w)) (tr (bitv (beqL (tr w.length) Lt)))) (walkA (enc w Q))

theorem pB_bit (n L : Nat) (ps : List (Prod (List Bool) Bool)) (w : List Bool) :
    rdW (pB (tr (n + 1)) (tr L) (enc (tr ps.length) (pchain ps)) w) 0 =
      ((goodB n w.length (toV w.length w) && beqL (tr w.length) (tr L)) && Nat.beq (Found.Pnp2629.agreeing w ps) ps.length) := by
  unfold pB
  rw [andL_gen, rdW_bit, andL_gen, rdW_bit, Found.Pnp2672.goodF_val, rdW_bit, bitv_tr, Found.Pnp2629.walk_val, bitv_tr,
    Found.Owf147.tr_len, Found.Pnp2672.goodB_eq]

theorem tr_inj (a b : Nat) (h : tr a = tr b) : a = b := by
  have e := congrArg List.length h
  rw [Found.Owf147.tr_len, Found.Owf147.tr_len] at e
  exact e

/-- **The block test accepts exactly the codes of CdW.** -/
theorem pB_iff (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (w : List Bool) :
    rdW (pB (tr (n + 1)) (tr L) (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (pchain (pairsOf f (q.1 ++ [q.2])))) w) 0 = true <->
      InL w (CdW n L L f q) := by
  rw [pB_bit]
  constructor
  · intro h
    have hg := Found.Pnp2665.and_l (Found.Pnp2665.and_l h)
    have hl : w.length = L := tr_inj _ _ (Found.Pnp2656.beqL_eq _ _ (Found.Pnp2665.and_r (Found.Pnp2665.and_l h)))
    have ha := (agree_right f w _).mp ((Found.Pnp2629.agree_all w _).mp (Found.Pnp2665.and_r h))
    rw [hl] at hg ha
    exact InL_filt_of _ w ha _ (InL_filt_of _ w hg _ (mem_InL w _ (Found.Pnp2668.mem_allBits L w hl)))
  · intro h
    have hl : w.length = L := Found.Pnp2665.cd_len n L L f q w h
    have i1 := InL_filt_inv _ w _ h
    have i2 := InL_filt_inv _ w _ i1.2
    have ha : rightAll f (q.1 ++ [q.2]) (toV w.length w) = true := by rw [hl]; exact i1.1
    have hg : goodB n w.length (toV w.length w) = true := by rw [hl]; exact i2.1
    rw [hg, hl, Found.Pnp2654.beqL_self, (Found.Pnp2629.agree_all w _).mpr ((agree_right f w _).mpr ha)]
    rfl

theorem cf_pB (N1 Lt Q W : List Bool -> List Bool) (c1 : CompF T N1) (c2 : CompF T Lt) (c3 : CompF T Q) (c4 : CompF T W) :
    CompF T (fun z => pB (N1 z) (Lt z) (Q z) (W z)) := by
  have cg : CompF T (fun z => goodF (enc (N1 z) (W z))) :=
    cf_comp T T _ goodF (Found.Owf274.cf_cons2 T _ _ c1 c4) Found.Pnp2672.cf_goodF (fun _ _ => True.intro)
  have ce : CompF T (fun z => tr (bitv (beqL (tr (W z).length) (Lt z)))) :=
    Found.Owf310.cf_eq2 T _ _ (Found.Pnp1057.cf_len W c4) c2
  have cw : CompF T (fun z => walkA (enc (W z) (Q z))) :=
    cf_comp T T _ walkA (Found.Owf274.cf_cons2 T _ _ c4 c3) Found.Pnp2629.cf_walkA (fun _ _ => True.intro)
  exact Found.Pnp2672.cf_andL _ _ (Found.Pnp2672.cf_andL _ _ cg ce) cw

end Found.Pnp2673

#print axioms Found.Pnp2673.andL_gen
#print axioms Found.Pnp2673.rdW_bit
#print axioms Found.Pnp2673.bitv_tr
#print axioms Found.Pnp2673.nx
#print axioms Found.Pnp2673.agree_right
#print axioms Found.Pnp2673.InL_filt_of
#print axioms Found.Pnp2673.InL_filt_inv
#print axioms Found.Pnp2673.mem_InL
#print axioms Found.Pnp2673.pB_bit
#print axioms Found.Pnp2673.tr_inj
#print axioms Found.Pnp2673.pB_iff
#print axioms Found.Pnp2673.cf_pB
