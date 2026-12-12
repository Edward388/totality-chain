/-
  T330 piece 664. found/Pnp664 -- the tree loop on the register machine with bounds only on the
  nodes of Dom (route W, algorithmic side: Pnp654.tree_rm when the number of children and the
  code length are bounded only on the reachable nodes, as for the search nodes of Pnp658, whose
  number of children depends on the formula).

  One step and the iterates keep SB and Dom when the nodes of Dom have at most K children
  (sb_stepD, sb_iterD). The program of tree_rmD depends only on the node operations on Dom; the
  bounds Kc and Lc are needed only on a set Rc of nodes closed under children containing the start
  node (for the search: one formula), so one program serves all formulas (stB_lenD, tree_rmD).
    * sb_stepD, sb_iterD, stB_lenD, tree_rmD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp654

namespace Found.Pnp664

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf4 (resRM)
open Found.Owf127 (maxR)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL stepI)
open Found.Owf132 (CompN)
open Found.Owf188 (QOf)
open Found.Owf216 (step_eq)
open Found.Owf219 (CompF)
open Found.Owf305 (bitv)
open Found.Pnp611 (val)
open Found.Pnp613 (IterW hF dl lb dl_snoc lb_snoc it_resW itTW)
open Found.Pnp614 (cList)
open Found.Pnp629 (flg)
open Found.Pnp631 (NZ)
open Found.Pnp635 (mapF stepG iterG tv nd run_tree)
open Found.Pnp648 (cS stG stepK SG PC PK)
open Found.Pnp651 (acc_le_tv nz_bits cList_len stG_len)
open Found.Pnp652 (stepB iterB iterB_rel)
open Found.Pnp653 (gK hK cf_gK iterW_valB stop_runB NEB flg_nilK flg_consK flg_oneK)
open Found.Pnp650 (SB sb_push sb_len sb_one)
open Found.Pnp649 (dom_step)
open Found.Pnp654 (NB z0T sb_fuel dom0 dl_trajB flagsB hK_eq)

theorem sb_stepD {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (Dom : α -> Prop) (M K : Nat)
    (hK : forall x, Dom x -> (kids x).length <= K) (a : Nat) :
    forall S : List (Nat × α), SB M K S -> (forall p, p ∈ S -> Dom p.2) -> SB M K (stepG lf v kids a S).2
  | [], h, _ => h
  | (0, _) :: _, h, _ => h.2
  | (m + 1, x) :: S, h, hS => by
    cases e : lf x with
    | true =>
      rw [Found.Pnp648.sg_leaf lf v kids a m x S e]
      exact h.2
    | false =>
      rw [Found.Pnp648.sg_inner lf v kids a m x S e]
      exact sb_push M K m S h.2 h.1 (kids x) (hK x (hS (m + 1, x) (List.Mem.head S)))

theorem sb_iterD {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (Dom : α -> Prop) (M K : Nat)
    (hK : forall x, Dom x -> (kids x).length <= K)
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y) :
    forall (j : Nat) (p : Nat × List (Nat × α)), SB M K p.2 -> (forall q, q ∈ p.2 -> Dom q.2) ->
      SB M K (iterG lf v kids j p).2 /\ forall q, q ∈ (iterG lf v kids j p).2 -> Dom q.2
  | 0, _, h, hd => ⟨h, hd⟩
  | j + 1, p, h, hd => by
    have ⟨r1, r2⟩ := sb_iterD lf v kids Dom M K hK hD j p h hd
    exact ⟨sb_stepD lf v kids Dom M K hK _ _ r1 r2, dom_step lf v kids Dom hD _ _ r2⟩

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
  (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
  (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
  (hv : forall x, Dom x -> val (vB (cd x)) = v x)
  (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
  (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
  (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys)
include hl hv hk hD hne

omit hl hk in
theorem stB_lenD (Rc : α -> Prop) (hR : forall x, Rc x -> lf x = false -> forall y, y ∈ kids x -> Rc y)
    (E Kc Lc m : Nat) (x : α) (hx : Dom x) (hxR : Rc x) (hKc : 1 <= Kc)
    (hkc : forall y, Dom y -> Rc y -> (kids y).length <= Kc)
    (hLc : forall y, Dom y -> Rc y -> (cd y).length <= Lc) (hE : tv lf v kids m x <= 2 ^ E) (i : Nat) :
    (stG cd (iterB lf kids cd vB i ([], [(m, x)])).1 (iterB lf kids cd vB i ([], [(m, x)])).2).length <= NB E m Kc Lc := by
  have h0 := dom0 Dom m x hx
  have ⟨r1, r2, r3, _⟩ := iterB_rel lf v kids cd vB Dom hv hD [] [(m, x)] h0 True.intro i
  have h0' : forall q, q ∈ [(m, x)] -> (Dom q.2 /\ Rc q.2) := fun q hq => by
    cases hq with
    | head => exact ⟨hx, hxR⟩
    | tail _ h => cases h
  have ⟨hSB', hD'⟩ := sb_iterD lf v kids (fun y => Dom y /\ Rc y) m Kc (fun y hy => hkc y hy.1 hy.2)
    (fun y hy he z hz => ⟨hD y hy.1 he z hz, hR y hy.2 he z hz⟩) i (val [], [(m, x)]) (sb_one m Kc hKc x) h0'
  have hSB : SB m Kc (iterB lf kids cd vB i ([], [(m, x)])).2 := by rw [r1]; exact hSB'
  have hDR : forall q, q ∈ (iterB lf kids cd vB i ([], [(m, x)])).2 -> (Dom q.2 /\ Rc q.2) := by rw [r1]; exact hD'
  have hA : (iterB lf kids cd vB i ([], [(m, x)])).1.length <= E + 1 := by
    refine nz_bits E _ r3 ?_
    rw [r2]
    exact Nat.le_trans (acc_le_tv lf v kids hne m x i) hE
  have hC : (cList (cS cd) (iterB lf kids cd vB i ([], [(m, x)])).2).length <= (m + 1) * Kc * (2 * (m + m + 2 + Lc) + 2) :=
    Nat.le_trans (cList_len cd m Lc _ (fun p hp => ⟨sb_fuel m Kc hKc _ hSB p hp, hLc p.2 (hDR p hp).1 (hDR p hp).2⟩))
      (Nat.mul_le_mul_right _ (sb_len m Kc _ hSB))
  rw [stG_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hA hA) 2)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hC hC) 2) 0)
end

theorem tree_rmD {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
    (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
    (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
    (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys)
    (clf : CompF (PC cd Dom) lfB) (cvB : CompF (PC cd Dom) vB) (ckB : CompF (PK cd Dom) kB)
    (cd0 : CompF (fun _ => True) (fun _ => d0)) (hd0 : PC cd Dom d0) :
    Exists fun Q : PE => Exists fun I : List Found.Pnp20.Ins =>
      forall (Rc : α -> Prop), (forall x, Rc x -> lf x = false -> forall y, y ∈ kids x -> Rc y) ->
      forall (E Kc Lc m : Nat) (x : α), Dom x -> Rc x -> 1 <= Kc -> (forall y, Dom y -> Rc y -> (kids y).length <= Kc) ->
        (forall y, Dom y -> Rc y -> (cd y).length <= Lc) -> tv lf v kids m x <= 2 ^ E ->
        Exists fun K => Exists fun a => K <= nd lf kids m x /\ val a = tv lf v kids m x /\
          forall T, itTW (NB E m Kc Lc) K (z0T cd m x).length (NB E m Kc Lc + pe Q (NB E m Kc Lc))
              (Found.Pnp36.ecost Q (NB E m Kc Lc))
              (Found.Owf215.itB (NB E m Kc Lc) (pe Q (NB E m Kc Lc)) (NB E m Kc Lc + pe Q (NB E m Kc Lc)) (maxR I + 17)) <= T ->
            resRM (IterW Q I) T (enc (tr (NB E m Kc Lc)) (enc (tr 0) (z0T cd m x))) = some (stG cd a []) := by
  have ⟨Fs, cf, hc⟩ := cf_gK lf kids cd lfB vB kB d0 Dom hl hk clf cvB ckB cd0 hd0
  refine ⟨QOf Fs cf, CompN Fs cf, ?_⟩
  intro Rc hR E Kc Lc m x hx hxR hKc hkc hLc hE
  have ⟨K, hKn, hEm, hV, _, hN⟩ := stop_runB lf v kids cd vB Dom hv hD hne m x hx
  refine ⟨K, (iterB lf kids cd vB K ([], [(m, x)])).1, hKn, hV, ?_⟩
  intro T hT
  have h0 := dom0 Dom m x hx
  have traj : forall i, SG cd Dom (dl (iterL (fun w => gK lfB vB kB d0 (dl w)) i (z0T cd m x))) /\
      (dl (iterL (fun w => gK lfB vB kB d0 (dl w)) i (z0T cd m x))).length <= NB E m Kc Lc := fun i => by
    have e : dl (iterL (fun w => gK lfB vB kB d0 (dl w)) i (z0T cd m x)) =
        stG cd (iterB lf kids cd vB i ([], [(m, x)])).1 (iterB lf kids cd vB i ([], [(m, x)])).2 :=
      dl_trajB lf v kids cd lfB vB kB d0 Dom hl hv hk hD m x hx i
    rw [e]
    exact ⟨⟨_, _, rfl, (iterB_rel lf v kids cd vB Dom hv hD [] [(m, x)] h0 True.intro i).2.2.2⟩,
      stB_lenD lf v kids cd vB Dom hv hD hne Rc hR E Kc Lc m x hx hxR hKc hkc hLc hE i⟩
  have eqK := hK_eq (gK lfB vB kB d0) (SG cd Dom) Fs cf hc (NB E m Kc Lc) K (z0T cd m x) (fun i _ => traj i)
  have eqj : forall j, j < K -> iterL (hF (QOf Fs cf) (CompN Fs cf) (NB E m Kc Lc)) j (z0T cd m x) =
      iterL (fun w => gK lfB vB kB d0 (dl w)) j (z0T cd m x) :=
    fun j _ => hK_eq (gK lfB vB kB d0) (SG cd Dom) Fs cf hc (NB E m Kc Lc) j (z0T cd m x) (fun i _ => traj i)
  have ⟨f1, f2⟩ := flagsB lf v kids cd lfB vB kB d0 Dom hl hv hk hD m x hx K hEm hN
  have hz : (z0T cd m x).length <= NB E m Kc Lc + pe (QOf Fs cf) (NB E m Kc Lc) + 1 := by
    have e : (z0T cd m x).length = (stG cd [] [(m, x)]).length + 1 := Found.Owf140.lenB_app _ [true]
    rw [e]
    exact Nat.succ_le_succ (Nat.le_trans (stB_lenD lf v kids cd vB Dom hv hD hne Rc hR E Kc Lc m x hx hxR hKc hkc hLc hE 0)
      (Nat.le_add_right _ _))
  have r := it_resW (QOf Fs cf) (CompN Fs cf) (NB E m Kc Lc) K (NB E m Kc Lc + pe (QOf Fs cf) (NB E m Kc Lc)) (z0T cd m x) hz
    (Nat.le_add_left _ _) (fun j hj => by rw [eqj j hj]; exact f1 j hj) (by rw [eqK]; exact f2) T hT
  have dK : dl (iterL (fun w => gK lfB vB kB d0 (dl w)) K (z0T cd m x)) =
      stG cd (iterB lf kids cd vB K ([], [(m, x)])).1 (iterB lf kids cd vB K ([], [(m, x)])).2 :=
    dl_trajB lf v kids cd lfB vB kB d0 Dom hl hv hk hD m x hx K
  rw [r, eqK, dK, hEm]


end Found.Pnp664

#print axioms Found.Pnp664.sb_stepD
#print axioms Found.Pnp664.sb_iterD
#print axioms Found.Pnp664.stB_lenD
#print axioms Found.Pnp664.tree_rmD
