/-
  T330 piece 625. found/Pnp625 -- a run of zeros of a given length is computed (route W,
  algorithmic side: padding of the binary accumulator before adding 2^j).

  zs k is the list of k zeros. The loop state enc o (enc y []) holds the zeros so far and the rest
  y of the input. One step (gZ) appends one zero when y is not empty (tk |tk 1 y| [0], Pnp624.fz)
  and drops one bit. gZ is computed (cf_gZ); running it |w| times from o = [] gives zsF, computed
  on every string (cf_zsF), with value zs |w| (zsF_val).
    * zs, gZ, zsF;
    * gZ_gen, gZ_cons, gZ_nil, iter_fixZ, app_zs, run, iter_formZ, sz_e, sz_e2, cf_gZ, cf_zsF, zsF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp624

namespace Found.Pnp625

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp238 (app_assoc' len_app')
open Found.Pnp622 (tk1 dp1)
open Found.Pnp624 (fz len_dp_le' k1 k2)

def zs : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: zs k

def gZ (z : List Bool) : List Bool :=
  enc (fE z ++ tk (tk 1 (fE (sE z))).length fz) (enc (dp 1 (fE (sE z))) [])

def zsF (w : List Bool) : List Bool := fE (iterL gZ w.length (enc [] (enc w [])))

theorem gZ_gen (o y : List Bool) : gZ (enc o (enc y [])) = enc (o ++ tk (tk 1 y).length fz) (enc (dp 1 y) []) := by
  show enc (fE (enc o (enc y [])) ++ tk (tk 1 (fE (sE (enc o (enc y []))))).length fz)
    (enc (dp 1 (fE (sE (enc o (enc y []))))) []) = _
  rw [sE_enc, fE_enc, fE_enc]

theorem gZ_cons (o : List Bool) (b : Bool) (y : List Bool) : gZ (enc o (enc (b :: y) [])) = enc (o ++ [false]) (enc y []) := by
  rw [gZ_gen, tk1, dp1]
  try rfl

theorem gZ_nil (o : List Bool) : gZ (enc o (enc [] [])) = enc o (enc [] []) := by
  rw [gZ_gen]
  show enc (o ++ []) (enc [] []) = _
  rw [Found.Owf125.app_nil']

theorem iter_fixZ (o : List Bool) : forall i : Nat, iterL gZ i (enc o (enc [] [])) = enc o (enc [] [])
  | 0 => rfl
  | i + 1 => by
    show iterL gZ i (gZ (enc o (enc [] []))) = _
    rw [gZ_nil]
    exact iter_fixZ o i

theorem app_zs (o : List Bool) (k : Nat) : (o ++ [false]) ++ zs k = o ++ zs (k + 1) := app_assoc' o [false] (zs k)

theorem run : forall (y o : List Bool) (i : Nat), y.length <= i ->
    iterL gZ i (enc o (enc y [])) = enc (o ++ zs y.length) (enc [] [])
  | [], o, i, _ => by
    rw [iter_fixZ]
    exact congrArg (fun t => enc t (enc [] [])) (Found.Owf125.app_nil' o).symm
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b :: y, o, i + 1, h => by
    show iterL gZ i (gZ (enc o (enc (b :: y) []))) = _
    rw [gZ_cons, run y (o ++ [false]) i (Nat.le_of_succ_le_succ h), app_zs]
    try rfl

theorem iter_formZ : forall (i : Nat) (o y : List Bool),
    Exists fun o' => Exists fun y' => iterL gZ i (enc o (enc y [])) = enc o' (enc y' []) /\
      o'.length <= o.length + i /\ y'.length <= y.length
  | 0, o, y => ⟨o, y, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | i + 1, o, y => by
    have ⟨o', y', e, h1, h2⟩ := iter_formZ i (o ++ tk (tk 1 y).length fz) (dp 1 y)
    refine ⟨o', y', ?_, ?_, Nat.le_trans h2 (len_dp_le' 1 y)⟩
    · show iterL gZ i (gZ (enc o (enc y []))) = _
      rw [gZ_gen]
      exact e
    · have hb : (tk (tk 1 y).length fz).length <= 1 := by
        cases y with
        | nil => exact Nat.zero_le 1
        | cons b w =>
          rw [tk1]
          exact Nat.le_refl 1
      rw [len_app'] at h1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hb _) i) (Nat.le_of_eq (k1 _ _)))

def SZ (z : List Bool) : Prop := Exists fun o => Exists fun y => z = enc o (enc y [])

theorem sz_e (z : List Bool) (h : SZ z) : IsE z := by
  have ⟨o, y, hz⟩ := h
  exact ⟨o, _, hz⟩

theorem sz_e2 (z : List Bool) (h : SZ z) : IsE2 z := by
  have ⟨o, y, hz⟩ := h
  exact ⟨o, y, [], hz⟩

theorem cf_gZ : CompF SZ gZ := by
  have cA : CompF SZ fE := cf_mono IsE SZ fE cf_fst sz_e
  have cY : CompF SZ (fun z => fE (sE z)) := cf_mono IsE2 SZ _ cf_snd sz_e2
  have cT1 : CompF SZ (fun z => tk 1 (fE (sE z))) :=
    cf_tk2 SZ (fun _ => tr 1) _ (cf_one SZ) cY (fun _ => 1) (fun _ _ => rfl)
  have cL : CompF SZ (fun z => tr (tk 1 (fE (sE z))).length) :=
    cf_comp SZ (fun _ => True) _ (fun y => tr y.length) cT1 (cf_len _) (fun _ _ => True.intro)
  have cZ : CompF SZ (fun _ => fz) :=
    cf_tk2 SZ (fun _ => tr 1) (fun _ => enc (tr 1) []) (cf_one SZ) (cf_cons2 SZ _ _ (cf_one SZ) (cf_nil SZ))
      (fun _ => 1) (fun _ _ => rfl)
  have cE : CompF SZ (fun z => tk (tk 1 (fE (sE z))).length fz) :=
    cf_tk2 SZ _ (fun _ => fz) cL cZ (fun z => (tk 1 (fE (sE z))).length) (fun _ _ => rfl)
  have cD : CompF SZ (fun z => dp 1 (fE (sE z))) := cf_dp2 SZ (fun _ => tr 1) _ (cf_one SZ) cY (fun _ => 1) (fun _ _ => rfl)
  exact cf_ext SZ _ _ (cf_cons2 SZ _ _ (cf_app2 SZ _ _ cA cE) (cf_cons2 SZ _ _ cD (cf_nil SZ))) (fun _ _ => rfl)

theorem cf_zsF : CompF (fun _ => True) zsF := by
  have cI : CompF (fun _ => True) (fun w => iterL gZ w.length (enc [] (enc w []))) := by
    refine cf_iterG (fun _ => True) SZ gZ (fun w => enc [] (enc w [])) (fun w => tr w.length) (fun w => w.length) cf_gZ
      (cf_cons2 _ _ _ (cf_nil _) (cf_cons2 _ _ _ (cf_id _) (cf_nil _))) (cf_len _) (fun _ _ => rfl)
      (.add (.mul (.c 4) .x) (.c 4)) ?_
    intro w _ i hi
    have ⟨o', y', e, h1, h2⟩ := iter_formZ i [] w
    show SZ (iterL gZ i (enc [] (enc w []))) /\ (iterL gZ i (enc [] (enc w []))).length <= 4 * w.length + 4
    rw [e]
    refine ⟨⟨o', y', rfl⟩, ?_⟩
    have ha : o'.length <= w.length := Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_of_lt hi))
    rw [enc_len, enc_len, ← k2]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2) _)
  exact cf_comp (fun _ => True) IsE _ fE cI cf_fst (fun w _ => by
    have ⟨o', y', e, _⟩ := iter_formZ w.length [] w
    show IsE (iterL gZ w.length (enc [] (enc w [])))
    rw [e]
    exact ⟨o', _, rfl⟩)

/-- The value: |w| zeros. -/
theorem zsF_val (w : List Bool) : zsF w = zs w.length := by
  show fE (iterL gZ w.length (enc [] (enc w []))) = _
  rw [run w [] w.length (Nat.le_refl _)]
  exact fE_enc _ _

end Found.Pnp625

#print axioms Found.Pnp625.gZ_gen
#print axioms Found.Pnp625.gZ_cons
#print axioms Found.Pnp625.gZ_nil
#print axioms Found.Pnp625.iter_fixZ
#print axioms Found.Pnp625.app_zs
#print axioms Found.Pnp625.run
#print axioms Found.Pnp625.iter_formZ
#print axioms Found.Pnp625.sz_e
#print axioms Found.Pnp625.sz_e2
#print axioms Found.Pnp625.cf_gZ
#print axioms Found.Pnp625.cf_zsF
#print axioms Found.Pnp625.zsF_val
