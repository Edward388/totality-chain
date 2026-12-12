/-
  T330 piece 652. found/Pnp652 -- the binary tree loop (route W, algorithmic side: the coded step
  of Pnp648 as an exact map on pairs of a binary accumulator and a stack).

  stepB is the step of Pnp635.stepG with the count kept in binary and added by Pnp640.addBF. On the
  nodes of Dom the coded step is exactly stepB on codes (step_codeB), and stepB follows stepG: the
  same stack, the count as value, no high zeros kept (stepB_rel). The iterates
  iterB follow iterG in the same way along any run from a stack in Dom (iterB_rel), and j coded
  steps are j steps of iterB on codes (iterK_val).
    * stepB, iterB;
    * sb_leaf, sb_inner, step_codeB, stepB_rel, iterB_rel, shiftB, iterK_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp651

namespace Found.Pnp652

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf305 (bitv)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp611 (val)
open Found.Pnp614 (cList)
open Found.Pnp618 (sET sET_val)
open Found.Pnp622 (dp1)
open Found.Pnp628 (cList_app)
open Found.Pnp631 (NZ)
open Found.Pnp635 (mapF stepG iterG)
open Found.Pnp640 (addBF addBF_val)
open Found.Pnp648 (cS stG stepK cdS cdS_head tk1_enc tk1_tr0 tk1_trs len_t len_f step_parts sg_leaf sg_inner nz_addBF)
open Found.Pnp649 (dom_step iter_shift)

section
variable {α : Type} (lf : α -> Bool) (kids : α -> List α) (cd : α -> List Bool) (vB : List Bool -> List Bool)

/-- One step with the count in binary. -/
def stepB (a : List Bool) : List (Nat × α) -> List Bool × List (Nat × α)
  | [] => (a, [])
  | (0, _) :: S => (a, S)
  | (m + 1, x) :: S => match lf x with
    | true => (addBF (enc a (enc (vB (cd x)) [])), S)
    | false => (a, mapF m (kids x) ++ S)

def iterB : Nat -> List Bool × List (Nat × α) -> List Bool × List (Nat × α)
  | 0, p => p
  | j + 1, p => stepB lf kids cd vB (iterB j p).1 (iterB j p).2
end

theorem sb_leaf {α : Type} (lf : α -> Bool) (kids : α -> List α) (cd : α -> List Bool) (vB : List Bool -> List Bool)
    (a : List Bool) (m : Nat) (x : α) (S : List (Nat × α)) (h : lf x = true) :
    stepB lf kids cd vB a ((m + 1, x) :: S) = (addBF (enc a (enc (vB (cd x)) [])), S) := by
  show (match lf x with
    | true => (addBF (enc a (enc (vB (cd x)) [])), S)
    | false => (a, mapF m (kids x) ++ S)) = _
  rw [h]

theorem sb_inner {α : Type} (lf : α -> Bool) (kids : α -> List α) (cd : α -> List Bool) (vB : List Bool -> List Bool)
    (a : List Bool) (m : Nat) (x : α) (S : List (Nat × α)) (h : lf x = false) :
    stepB lf kids cd vB a ((m + 1, x) :: S) = (a, mapF m (kids x) ++ S) := by
  show (match lf x with
    | true => (addBF (enc a (enc (vB (cd x)) [])), S)
    | false => (a, mapF m (kids x) ++ S)) = _
  rw [h]

/-- The coded step is stepB on codes. -/
theorem step_codeB {α : Type} (lf : α -> Bool) (kids : α -> List α) (cd : α -> List Bool)
    (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
    (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
    (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
    (a : List Bool) (S : List (Nat × α)) (hS : forall p, p ∈ S -> Dom p.2) :
    stepK lfB vB kB d0 (stG cd a S) = stG cd (stepB lf kids cd vB a S).1 (stepB lf kids cd vB a S).2 := by
  cases S with
  | nil =>
    show selE (stG cd a []) _ (tk 1 (fE (sE (enc a (enc [] []))))).length 0 = stG cd a []
    rw [(step_parts a []).2]
    exact sel_le _ _ 0 0 (Nat.le_refl 0)
  | cons p S =>
    obtain ⟨m, x⟩ := p
    have hx : Dom x := hS (m, x) (List.Mem.head S)
    have e1 := (step_parts a (cList (cS cd) ((m, x) :: S))).1
    have e2 := (step_parts a (cList (cS cd) ((m, x) :: S))).2
    have e3 : fET (cList (cS cd) ((m, x) :: S)) = enc (tr m) (cd x) := fET_enc _ _
    have e4 : sET (cList (cS cd) ((m, x) :: S)) = cList (cS cd) S := by rw [sET_val]; exact sE_enc _ _
    have e5 : (tk 1 (cList (cS cd) ((m, x) :: S))).length = 1 := tk1_enc _ _
    have e6 := cdS_head cd d0 m x S
    have ez : stG cd a ((m, x) :: S) = enc a (enc (cList (cS cd) ((m, x) :: S)) []) := rfl
    show selE (stG cd a ((m, x) :: S))
      (selE (enc (fE (stG cd a ((m, x) :: S))) (enc (sET (fE (sE (stG cd a ((m, x) :: S))))) []))
        (selE (enc (fE (stG cd a ((m, x) :: S))) (enc (kB (enc (dp 1 (fET (fET (fE (sE (stG cd a ((m, x) :: S)))))))
            (cdS d0 (fE (sE (stG cd a ((m, x) :: S)))))) ++ sET (fE (sE (stG cd a ((m, x) :: S))))) []))
          (enc (addBF (enc (fE (stG cd a ((m, x) :: S))) (enc (vB (cdS d0 (fE (sE (stG cd a ((m, x) :: S)))))) [])))
            (enc (sET (fE (sE (stG cd a ((m, x) :: S))))) []))
          (lfB (cdS d0 (fE (sE (stG cd a ((m, x) :: S)))))).length 0)
        (tk 1 (fET (fET (fE (sE (stG cd a ((m, x) :: S))))))).length 0)
      (tk 1 (fE (sE (stG cd a ((m, x) :: S))))).length 0 =
        stG cd (stepB lf kids cd vB a ((m, x) :: S)).1 (stepB lf kids cd vB a ((m, x) :: S)).2
    rw [ez, e1, e2, e3, e4, e5, e6, fET_enc, sel_gt _ _ 1 0 (Nat.succ_pos 0)]
    cases m with
    | zero =>
      rw [tk1_tr0, sel_le _ _ 0 0 (Nat.le_refl 0)]
      try rfl
    | succ m' =>
      rw [tk1_trs, sel_gt _ _ 1 0 (Nat.succ_pos 0), hl x hx]
      cases e : lf x with
      | true =>
        rw [len_t, sel_gt _ _ 1 0 (Nat.succ_pos 0), sb_leaf lf kids cd vB a m' x S e]
        try rfl
      | false =>
        rw [len_f, sel_le _ _ 0 0 (Nat.le_refl 0), sb_inner lf kids cd vB a m' x S e]
        show enc a (enc (kB (enc (dp 1 (true :: tr m')) (cd x)) ++ cList (cS cd) S) []) =
          enc a (enc (cList (cS cd) (mapF m' (kids x) ++ S)) [])
        rw [dp1, hk m' x hx, cList_app]

/-- stepB follows stepG. -/
theorem stepB_rel {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (vB : List Bool -> List Bool) (Dom : α -> Prop) (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (a : List Bool) : forall S : List (Nat × α), (forall p, p ∈ S -> Dom p.2) ->
      (stepB lf kids cd vB a S).2 = (stepG lf v kids (val a) S).2 /\
      val (stepB lf kids cd vB a S).1 = (stepG lf v kids (val a) S).1 /\
      (NZ a -> NZ (stepB lf kids cd vB a S).1)
  | [], _ => ⟨rfl, rfl, fun h => h⟩
  | (0, _) :: _, _ => ⟨rfl, rfl, fun h => h⟩
  | (m + 1, x) :: S, hS => by
    cases e : lf x with
    | true =>
      rw [sb_leaf lf kids cd vB a m x S e, sg_leaf lf v kids (val a) m x S e]
      refine ⟨rfl, ?_, fun h => nz_addBF a _ h⟩
      show val (addBF (enc a (enc (vB (cd x)) []))) = val a + v x
      rw [addBF_val, hv x (hS (m + 1, x) (List.Mem.head S))]
    | false =>
      rw [sb_inner lf kids cd vB a m x S e, sg_inner lf v kids (val a) m x S e]
      exact ⟨rfl, rfl, fun h => h⟩

/-- iterB follows iterG along a run from a stack in Dom. -/
theorem iterB_rel {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (vB : List Bool -> List Bool) (Dom : α -> Prop) (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
    (a : List Bool) (S : List (Nat × α)) (hS : forall p, p ∈ S -> Dom p.2) (ha : NZ a) :
    forall j : Nat, (iterB lf kids cd vB j (a, S)).2 = (iterG lf v kids j (val a, S)).2 /\
      val (iterB lf kids cd vB j (a, S)).1 = (iterG lf v kids j (val a, S)).1 /\
      NZ (iterB lf kids cd vB j (a, S)).1 /\ (forall p, p ∈ (iterB lf kids cd vB j (a, S)).2 -> Dom p.2)
  | 0 => ⟨rfl, rfl, ha, hS⟩
  | j + 1 => by
    have ⟨r1, r2, r3, r4⟩ := iterB_rel lf v kids cd vB Dom hv hD a S hS ha j
    have ⟨s1, s2, s3⟩ := stepB_rel lf v kids cd vB Dom hv (iterB lf kids cd vB j (a, S)).1 _ r4
    refine ⟨?_, ?_, s3 r3, ?_⟩
    · show (stepB lf kids cd vB (iterB lf kids cd vB j (a, S)).1 (iterB lf kids cd vB j (a, S)).2).2 =
        (stepG lf v kids (iterG lf v kids j (val a, S)).1 (iterG lf v kids j (val a, S)).2).2
      rw [s1, r1, r2]
    · show val (stepB lf kids cd vB (iterB lf kids cd vB j (a, S)).1 (iterB lf kids cd vB j (a, S)).2).1 =
        (stepG lf v kids (iterG lf v kids j (val a, S)).1 (iterG lf v kids j (val a, S)).2).1
      rw [s2, r1, r2]
    · have d := dom_step lf v kids Dom hD (val (iterB lf kids cd vB j (a, S)).1) _ r4
      rw [← s1] at d
      exact d

theorem shiftB {α : Type} (lf : α -> Bool) (kids : α -> List α) (cd : α -> List Bool) (vB : List Bool -> List Bool)
    (i : Nat) (a : List Bool) (S : List (Nat × α)) :
    iterB lf kids cd vB i ((stepB lf kids cd vB a S).1, (stepB lf kids cd vB a S).2) = iterB lf kids cd vB (i + 1) (a, S) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show stepB lf kids cd vB (iterB lf kids cd vB i ((stepB lf kids cd vB a S).1, (stepB lf kids cd vB a S).2)).1
        (iterB lf kids cd vB i ((stepB lf kids cd vB a S).1, (stepB lf kids cd vB a S).2)).2 =
      stepB lf kids cd vB (iterB lf kids cd vB (i + 1) (a, S)).1 (iterB lf kids cd vB (i + 1) (a, S)).2
    rw [ih]

/-- j coded steps are j steps of iterB on codes. -/
theorem iterK_val {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
    (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
    (hl : forall x, Dom x -> lfB (cd x) = tr (bitv (lf x)))
    (hv : forall x, Dom x -> val (vB (cd x)) = v x)
    (hk : forall m x, Dom x -> kB (enc (tr m) (cd x)) = cList (cS cd) (mapF m (kids x)))
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y) :
    forall (j : Nat) (a : List Bool) (S : List (Nat × α)), (forall p, p ∈ S -> Dom p.2) ->
      iterL (stepK lfB vB kB d0) j (stG cd a S) =
        stG cd (iterB lf kids cd vB j (a, S)).1 (iterB lf kids cd vB j (a, S)).2
  | 0, _, _, _ => rfl
  | j + 1, a, S, hS => by
    show iterL (stepK lfB vB kB d0) j (stepK lfB vB kB d0 (stG cd a S)) = _
    rw [step_codeB lf kids cd lfB vB kB d0 Dom hl hk a S hS]
    have hS1 : forall p, p ∈ (stepB lf kids cd vB a S).2 -> Dom p.2 := by
      have r := (stepB_rel lf v kids cd vB Dom hv a S hS).1
      rw [r]
      exact dom_step lf v kids Dom hD (val a) S hS
    rw [iterK_val lf v kids cd lfB vB kB d0 Dom hl hv hk hD j _ _ hS1, shiftB lf kids cd vB j a S]

end Found.Pnp652

#print axioms Found.Pnp652.sb_leaf
#print axioms Found.Pnp652.sb_inner
#print axioms Found.Pnp652.step_codeB
#print axioms Found.Pnp652.stepB_rel
#print axioms Found.Pnp652.iterB_rel
#print axioms Found.Pnp652.shiftB
#print axioms Found.Pnp652.iterK_val
