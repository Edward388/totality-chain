/-
  T330 piece 624. found/Pnp624 -- the number of free variables of the cell code is computed
  (route W, algorithmic side: the exponent free rho n of a leaf of the search, Pnp327.free).

  The loop state enc a (enc y []) holds the count so far in unary and the rest y of the cell code.
  One step (gV) adds 1 when the first bit of y is 0 (an unassigned cell; fz = [0]) and drops two
  bits. gV is computed (cf_gV); running it |x| times from a = [] gives frF, computed on every
  string (cf_frF), and on the cell code of rho over n variables its value is 1^(free rho n)
  (frF_val; the first n steps read the cells, scan, and the rest leave the state fixed, fix_nil).
    * fz, gV, frF;
    * len_dp_le', iter_snoc, iter_add, gV_gen, k1, k2, iter_form, sv_e, sv_e2, cf_gV, cf_frF,
      step_cell, fix_nil, iter_fix, scan, frF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp622
import lib.Semi

namespace Found.Pnp624

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_pair cf_id IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf310 (cf_eq2)
open Found.Pnp238 (app_assoc' len_app')
open Found.Pnp258 (tr_add)
open Found.Pnp327 (free isNone)
open Found.Pnp607 (Asg)
open Found.Pnp615 (vC cell len_vC dp0)

def fz : List Bool := tk 1 (enc (tr 1) [])

def gV (z : List Bool) : List Bool :=
  enc (fE z ++ tr (bitv (beqL (tk 1 (fE (sE z))) fz))) (enc (dp 2 (fE (sE z))) [])

def frF (x : List Bool) : List Bool := fE (iterL gV x.length (enc [] (enc x [])))

theorem len_dp_le' : forall (n : Nat) (w : List Bool), (dp n w).length <= w.length
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: w => Nat.le_trans (len_dp_le' n w) (Nat.le_succ _)

theorem iter_snoc (g : List Bool -> List Bool) : forall (n : Nat) (x : List Bool), iterL g (n + 1) x = g (iterL g n x)
  | 0, _ => rfl
  | n + 1, x => iter_snoc g n (g x)

theorem iter_add (g : List Bool -> List Bool) (n : Nat) (x : List Bool) :
    forall m : Nat, iterL g (n + m) x = iterL g m (iterL g n x)
  | 0 => rfl
  | m + 1 => by
    show iterL g ((n + m) + 1) x = iterL g (m + 1) (iterL g n x)
    rw [iter_snoc g (n + m) x, iter_snoc g m (iterL g n x), iter_add g n x m]

theorem gV_gen (a y : List Bool) :
    gV (enc a (enc y [])) = enc (a ++ tr (bitv (beqL (tk 1 y) fz))) (enc (dp 2 y) []) := by
  show enc (fE (enc a (enc y [])) ++ tr (bitv (beqL (tk 1 (fE (sE (enc a (enc y []))))) fz)))
    (enc (dp 2 (fE (sE (enc a (enc y []))))) []) = _
  rw [sE_enc, fE_enc, fE_enc]

theorem k1 (a i : Nat) : a + 1 + i = a + (i + 1) := by lib_nat

theorem k2 (X : Nat) : X + X + 2 + (X + X + 2 + 0) = 4 * X + 4 := by lib_nat

theorem iter_form : forall (i : Nat) (a y : List Bool),
    Exists fun a' => Exists fun y' => iterL gV i (enc a (enc y [])) = enc a' (enc y' []) /\
      a'.length <= a.length + i /\ y'.length <= y.length
  | 0, a, y => ⟨a, y, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | i + 1, a, y => by
    have ⟨a', y', e, h1, h2⟩ := iter_form i (a ++ tr (bitv (beqL (tk 1 y) fz))) (dp 2 y)
    refine ⟨a', y', ?_, ?_, Nat.le_trans h2 (len_dp_le' 2 y)⟩
    · show iterL gV i (gV (enc a (enc y []))) = _
      rw [gV_gen]
      exact e
    · have hb : (tr (bitv (beqL (tk 1 y) fz))).length <= 1 := by
        cases beqL (tk 1 y) fz with
        | false => exact Nat.zero_le 1
        | true => exact Nat.le_refl 1
      rw [len_app'] at h1
      refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hb _) i) (Nat.le_of_eq (k1 _ _)))

def SV (z : List Bool) : Prop := Exists fun a => Exists fun y => z = enc a (enc y [])

theorem sv_e (z : List Bool) (h : SV z) : IsE z := by
  have ⟨a, y, hz⟩ := h
  exact ⟨a, _, hz⟩

theorem sv_e2 (z : List Bool) (h : SV z) : IsE2 z := by
  have ⟨a, y, hz⟩ := h
  exact ⟨a, y, [], hz⟩

theorem cf_gV : CompF SV gV := by
  have cA : CompF SV fE := cf_mono IsE SV fE cf_fst sv_e
  have cY : CompF SV (fun z => fE (sE z)) := cf_mono IsE2 SV _ cf_snd sv_e2
  have cT1 : CompF SV (fun z => tk 1 (fE (sE z))) :=
    cf_tk2 SV (fun _ => tr 1) _ (cf_one SV) cY (fun _ => 1) (fun _ _ => rfl)
  have cZ : CompF SV (fun _ => fz) :=
    cf_tk2 SV (fun _ => tr 1) (fun _ => enc (tr 1) []) (cf_one SV) (cf_cons2 SV _ _ (cf_one SV) (cf_nil SV))
      (fun _ => 1) (fun _ _ => rfl)
  have c2 : CompF SV (fun _ => tr 2) := cf_ext SV _ _ (cf_app2 SV _ _ (cf_one SV) (cf_one SV)) (fun _ _ => rfl)
  have cD : CompF SV (fun z => dp 2 (fE (sE z))) := cf_dp2 SV (fun _ => tr 2) _ c2 cY (fun _ => 2) (fun _ _ => rfl)
  exact cf_ext SV _ _ (cf_cons2 SV _ _ (cf_app2 SV _ _ cA (cf_eq2 SV _ _ cT1 cZ)) (cf_cons2 SV _ _ cD (cf_nil SV)))
    (fun _ _ => rfl)

theorem cf_frF : CompF (fun _ => True) frF := by
  have cI : CompF (fun _ => True) (fun x => iterL gV x.length (enc [] (enc x []))) := by
    refine cf_iterG (fun _ => True) SV gV (fun x => enc [] (enc x [])) (fun x => tr x.length) (fun x => x.length) cf_gV
      (cf_cons2 _ _ _ (cf_nil _) (cf_cons2 _ _ _ (cf_id _) (cf_nil _))) (cf_len _) (fun _ _ => rfl)
      (.add (.mul (.c 4) .x) (.c 4)) ?_
    intro x _ i hi
    have ⟨a', y', e, h1, h2⟩ := iter_form i [] x
    show SV (iterL gV i (enc [] (enc x []))) /\ (iterL gV i (enc [] (enc x []))).length <= 4 * x.length + 4
    rw [e]
    refine ⟨⟨a', y', rfl⟩, ?_⟩
    have ha : a'.length <= x.length := Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_of_lt hi))
    rw [enc_len, enc_len, ← k2]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2) _)
  exact cf_comp (fun _ => True) IsE _ fE cI cf_fst (fun x _ => by
    have ⟨a', y', e, _⟩ := iter_form x.length [] x
    show IsE (iterL gV x.length (enc [] (enc x [])))
    rw [e]
    exact ⟨a', _, rfl⟩)

theorem step_cell (a r : List Bool) (c : Option Bool) :
    gV (enc a (enc (cell c ++ r) [])) = enc (a ++ tr (isNone c)) (enc r []) := by
  rw [gV_gen]
  cases c with
  | none =>
    show enc (a ++ tr 1) (enc (dp 0 r) []) = enc (a ++ tr 1) (enc r [])
    rw [dp0]
  | some b => cases b with
    | false =>
      show enc (a ++ tr 0) (enc (dp 0 r) []) = enc (a ++ tr 0) (enc r [])
      rw [dp0]
    | true =>
      show enc (a ++ tr 0) (enc (dp 0 r) []) = enc (a ++ tr 0) (enc r [])
      rw [dp0]

theorem fix_nil (a : List Bool) : gV (enc a (enc [] [])) = enc a (enc [] []) := by
  rw [gV_gen]
  show enc (a ++ []) (enc [] []) = enc a (enc [] [])
  rw [Found.Owf125.app_nil']

theorem iter_fix (a : List Bool) : forall i : Nat, iterL gV i (enc a (enc [] [])) = enc a (enc [] [])
  | 0 => rfl
  | i + 1 => by
    show iterL gV i (gV (enc a (enc [] []))) = _
    rw [fix_nil]
    exact iter_fix a i

/-- Reading the first n cells. -/
theorem scan (rho : Asg) : forall (n : Nat) (a r : List Bool),
    iterL gV n (enc a (enc (vC rho n ++ r) [])) = enc (a ++ tr (free rho n)) (enc r [])
  | 0, a, r => by
    show enc a (enc r []) = enc (a ++ []) (enc r [])
    rw [Found.Owf125.app_nil']
  | n + 1, a, r => by
    rw [iter_snoc]
    show gV (iterL gV n (enc a (enc ((vC rho n ++ cell (rho n)) ++ r) []))) = _
    rw [app_assoc', scan rho n a (cell (rho n) ++ r), step_cell, app_assoc', tr_add]
    try rfl

/-- The value: 1^(free rho n). -/
theorem frF_val (rho : Asg) (n : Nat) : frF (vC rho n) = tr (free rho n) := by
  show fE (iterL gV (vC rho n).length (enc [] (enc (vC rho n) []))) = _
  have e : enc [] (enc (vC rho n) []) = enc [] (enc (vC rho n ++ []) []) := by rw [Found.Owf125.app_nil']
  rw [len_vC, iter_add, e, scan rho n [] [], iter_fix]
  exact fE_enc _ _

end Found.Pnp624

#print axioms Found.Pnp624.len_dp_le'
#print axioms Found.Pnp624.iter_snoc
#print axioms Found.Pnp624.iter_add
#print axioms Found.Pnp624.gV_gen
#print axioms Found.Pnp624.k1
#print axioms Found.Pnp624.k2
#print axioms Found.Pnp624.iter_form
#print axioms Found.Pnp624.sv_e
#print axioms Found.Pnp624.sv_e2
#print axioms Found.Pnp624.cf_gV
#print axioms Found.Pnp624.cf_frF
#print axioms Found.Pnp624.step_cell
#print axioms Found.Pnp624.fix_nil
#print axioms Found.Pnp624.iter_fix
#print axioms Found.Pnp624.scan
#print axioms Found.Pnp624.frF_val
