/-
  T330 piece 629. found/Pnp629 -- the search loop as a while loop on flagged codes (route W,
  algorithmic side: the step of Pnp628 with the flag bit read by the while stage of Pnp613).

  gW z = stepZ z ++ [flag], the flag 1 exactly when the stack of the new state is not empty
  (flg_nil, flg_cons), is computed on the states of the search (cf_gW). The while round reads the
  flag as the last bit and steps the rest (hW w = gW (dl w)); on flagged codes it follows the
  binary search loop iterC whatever the flags were (iterW_val). From the start state the stack
  becomes empty for the first time at a step K at most nd (first_empty, fix_after), so the while
  loop stops after K rounds with the count in binary, and K + 1 <= 2 lv (stop_run).
    * flg, gW, hW;
    * tr_s, flg_nil, flg_cons, stack_of, gW_val, iterC_shift, cf_gW, iterZ_val, iterW_val, NE, first_empty, fix_after,
      le_ex, stop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp628
import lib.Semi

namespace Found.Pnp629

open Found.RootComp (Lit Clause CNF)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE2 fE sE fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2)
open Found.Pnp327 (lv)
open Found.Pnp335 (count)
open Found.Pnp607 (Asg nd)
open Found.Pnp611 (val)
open Found.Pnp613 (dl dl_snoc)
open Found.Pnp614 (cList)
open Found.Pnp622 (cE)
open Found.Pnp623 (stepC iterC runC_count)
open Found.Pnp624 (fz)
open Found.Pnp628 (stS stepZ step_val SS cf_stepZ ss_e2)
open Found.Pnp620 (AllF)

/-- The flag of a coded stack: 1 when it is not empty. -/
def flg (s : List Bool) : List Bool := tk 1 (tr s.length ++ fz)

def gW (z : List Bool) : List Bool := stepZ z ++ flg (fE (sE (stepZ z)))

def hW (w : List Bool) : List Bool := gW (dl w)

theorem tr_s (A B : Nat) : A + 2 + B = (A + 1 + B) + 1 := by lib_nat

theorem flg_nil (n : Nat) : flg (cList (cE n) ([] : List (Nat × Asg))) = [false] := rfl

theorem flg_cons (n : Nat) (p : Nat × Asg) (S : List (Nat × Asg)) : flg (cList (cE n) (p :: S)) = [true] := by
  show tk 1 (tr (enc (cE n p) (cList (cE n) S)).length ++ fz) = [true]
  rw [enc_len, tr_s]
  exact Found.Pnp622.tk1 true _

theorem stack_of (n : Nat) (a : List Bool) (S : List (Nat × Asg)) (F : CNF) :
    fE (sE (stS n a S F)) = cList (cE n) S := by
  show fE (sE (enc a (enc (cList (cE n) S) (enc (Found.Pnp614.cF F) [])))) = _
  rw [sE_enc, fE_enc]

theorem gW_val (n : Nat) (F : CNF) (hF : AllF n F) (a : List Bool) (S : List (Nat × Asg)) :
    gW (stS n a S F) = stS n (stepC F n a S).1 (stepC F n a S).2 F ++ flg (cList (cE n) (stepC F n a S).2) := by
  show stepZ (stS n a S F) ++ flg (fE (sE (stepZ (stS n a S F)))) = _
  rw [step_val n F hF a S, stack_of]

theorem cf_gW : CompF SS gW := by
  have cZ : CompF SS stepZ := cf_stepZ
  have cS : CompF SS (fun z => fE (sE (stepZ z))) :=
    cf_comp SS IsE2 stepZ (fun y => fE (sE y)) cZ cf_snd (fun z h => by
      have ⟨n, a, S, F, hF, hz⟩ := h
      rw [hz, step_val n F hF a S]
      exact ⟨_, _, _, rfl⟩)
  have cL : CompF SS (fun z => tr (fE (sE (stepZ z))).length) :=
    cf_comp SS (fun _ => True) _ (fun y => tr y.length) cS (cf_len _) (fun _ _ => True.intro)
  have cFz : CompF SS (fun _ => fz) :=
    cf_tk2 SS (fun _ => tr 1) (fun _ => enc (tr 1) []) (cf_one SS) (cf_cons2 SS _ _ (cf_one SS) (cf_nil SS))
      (fun _ => 1) (fun _ _ => rfl)
  have cFl : CompF SS (fun z => flg (fE (sE (stepZ z)))) :=
    cf_tk2 SS (fun _ => tr 1) _ (cf_one SS) (cf_app2 SS _ _ cL cFz) (fun _ => 1) (fun _ _ => rfl)
  exact cf_app2 SS _ _ cZ cFl

theorem iterC_shift (F : CNF) (n : Nat) : forall (m : Nat) (a : List Bool) (S : List (Nat × Asg)),
    iterC F n m (stepC F n a S) = iterC F n (m + 1) (a, S)
  | 0, _, _ => rfl
  | m + 1, a, S => by
    show stepC F n (iterC F n m (stepC F n a S)).1 (iterC F n m (stepC F n a S)).2 =
      stepC F n (iterC F n (m + 1) (a, S)).1 (iterC F n (m + 1) (a, S)).2
    rw [iterC_shift F n m a S]

theorem iterZ_val (n : Nat) (F : CNF) (hF : AllF n F) : forall (m : Nat) (a : List Bool) (S : List (Nat × Asg)),
    iterL stepZ m (stS n a S F) = stS n (iterC F n m (a, S)).1 (iterC F n m (a, S)).2 F
  | 0, _, _ => rfl
  | m + 1, a, S => by
    show iterL stepZ m (stepZ (stS n a S F)) = _
    rw [step_val n F hF a S, iterZ_val n F hF m]
    exact congrArg (fun p : List Bool × List (Nat × Asg) => stS n p.1 p.2 F) (iterC_shift F n m a S)

/-- The while rounds follow the binary loop, whatever the flag. -/
theorem iterW_val (n : Nat) (F : CNF) (hF : AllF n F) : forall (m : Nat) (a : List Bool) (S : List (Nat × Asg)) (b : Bool),
    iterL hW (m + 1) (stS n a S F ++ [b]) =
      stS n (iterC F n (m + 1) (a, S)).1 (iterC F n (m + 1) (a, S)).2 F ++ flg (cList (cE n) (iterC F n (m + 1) (a, S)).2)
  | 0, a, S, b => by
    show gW (dl (stS n a S F ++ [b])) = _
    rw [dl_snoc, gW_val n F hF a S]
    try rfl
  | m + 1, a, S, b => by
    show iterL hW (m + 1) (gW (dl (stS n a S F ++ [b]))) = _
    rw [dl_snoc, gW_val n F hF a S]
    cases hs : (stepC F n a S).2 with
    | nil =>
      rw [flg_nil]
      have e := iterW_val n F hF m (stepC F n a S).1 (stepC F n a S).2 false
      rw [hs] at e
      rw [e]
      have e2 := iterC_shift F n (m + 1) a S
      have e3 : ((stepC F n a S).1, ([] : List (Nat × Asg))) = stepC F n a S :=
        congrArg (fun l => ((stepC F n a S).1, l)) hs.symm
      rw [e3]
      rw [e2]
    | cons p S' =>
      rw [flg_cons]
      have e := iterW_val n F hF m (stepC F n a S).1 (stepC F n a S).2 true
      rw [hs] at e
      rw [e]
      have e2 := iterC_shift F n (m + 1) a S
      have e3 : ((stepC F n a S).1, p :: S') = stepC F n a S :=
        congrArg (fun l => ((stepC F n a S).1, l)) hs.symm
      rw [e3]
      rw [e2]

/-- A stack that is not empty. -/
def NE (S : List (Nat × Asg)) : Prop := Exists fun p => Exists fun S' => S = p :: S'

theorem first_empty (F : CNF) (n : Nat) (x : List Bool × List (Nat × Asg)) : forall m : Nat,
    (forall i, i <= m -> NE (iterC F n i x).2) \/
    (Exists fun K => K <= m /\ (iterC F n K x).2 = [] /\ forall i, i < K -> NE (iterC F n i x).2)
  | 0 => by
    cases h : (iterC F n 0 x).2 with
    | nil => exact Or.inr ⟨0, Nat.le_refl 0, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | cons p S' =>
      refine Or.inl (fun i hi => ?_)
      have e : i = 0 := Nat.le_antisymm hi (Nat.zero_le _)
      rw [e]
      exact ⟨p, S', h⟩
  | m + 1 => by
    cases first_empty F n x m with
    | inr h =>
      have ⟨K, hK, h1, h2⟩ := h
      exact Or.inr ⟨K, Nat.le_succ_of_le hK, h1, h2⟩
    | inl h =>
      cases hs : (iterC F n (m + 1) x).2 with
      | nil => exact Or.inr ⟨m + 1, Nat.le_refl _, hs, fun i hi => h i (Nat.le_of_lt_succ hi)⟩
      | cons p S' =>
        refine Or.inl (fun i hi => ?_)
        cases Nat.lt_or_ge i (m + 1) with
        | inl hl => exact h i (Nat.le_of_lt_succ hl)
        | inr hg =>
          have e : i = m + 1 := Nat.le_antisymm hi hg
          rw [e]
          exact ⟨p, S', hs⟩

theorem fix_after (F : CNF) (n : Nat) (x : List Bool × List (Nat × Asg)) (K : Nat) (h : (iterC F n K x).2 = []) :
    forall j : Nat, iterC F n (K + j) x = iterC F n K x
  | 0 => rfl
  | j + 1 => by
    show stepC F n (iterC F n (K + j) x).1 (iterC F n (K + j) x).2 = _
    rw [fix_after F n x K h j, h]
    exact congrArg (fun l => ((iterC F n K x).1, l)) h.symm

theorem le_ex {K m : Nat} (h : K <= m) : Exists fun j => m = K + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    have ⟨j, e⟩ := ih
    exact ⟨j + 1, congrArg Nat.succ e⟩

/-- The while loop on flagged codes stops after K rounds, K + 1 <= 2 lv, with the count in binary. -/
theorem stop_run (F : CNF) (n t : Nat) (rho : Asg) :
    Exists fun K => K + 1 <= 2 * lv F t rho /\
      (iterC F n K ([], [(t, rho)])).2 = [] /\
      val (iterC F n K ([], [(t, rho)])).1 = count F n t rho /\
      forall i, i < K -> NE (iterC F n i ([], [(t, rho)])).2 := by
  have ⟨h1, h2, h3⟩ := runC_count F n t rho
  have pick : Exists fun K => K <= nd F t rho /\ (iterC F n K ([], [(t, rho)])).2 = [] /\
      forall i, i < K -> NE (iterC F n i ([], [(t, rho)])).2 := by
    cases first_empty F n ([], [(t, rho)]) (nd F t rho) with
    | inr h => exact h
    | inl h =>
      have ⟨p, S', e⟩ := h (nd F t rho) (Nat.le_refl _)
      rw [h2] at e
      cases e
  have ⟨K, hK, hE, hN⟩ := pick
  have ⟨j, ej⟩ := le_ex hK
  have fx := fix_after F n ([], [(t, rho)]) K hE j
  rw [← ej] at fx
  refine ⟨K, Nat.le_trans (Nat.succ_le_succ hK) h3, hE, ?_, hN⟩
  rw [← fx]
  exact h1

end Found.Pnp629

#print axioms Found.Pnp629.tr_s
#print axioms Found.Pnp629.flg_nil
#print axioms Found.Pnp629.flg_cons
#print axioms Found.Pnp629.stack_of
#print axioms Found.Pnp629.gW_val
#print axioms Found.Pnp629.cf_gW
#print axioms Found.Pnp629.iterZ_val
#print axioms Found.Pnp629.iterC_shift
#print axioms Found.Pnp629.iterW_val
#print axioms Found.Pnp629.first_empty
#print axioms Found.Pnp629.fix_after
#print axioms Found.Pnp629.le_ex
#print axioms Found.Pnp629.stop_run
