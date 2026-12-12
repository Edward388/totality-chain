/-
  T330 piece 626. found/Pnp626 -- adding one to a binary number is computed (route W, algorithmic
  side: Pnp611.inc, bits least significant first, as a loop with a carry).

  The loop state enc o (enc y (enc (1^c) [])) holds the bits written so far, the rest y and the
  carry c. One step (gI) writes the head bit of y when c = 0, and its flip when c = 1 (1 at the
  end of y), and keeps the carry exactly when c = 1 and the head is 1; it drops the head. gI is
  computed (cf_gI). Running it |w| + 1 times from o = [], c = 1 gives incF, computed on every
  string (cf_incF), with value inc w (incF_val; with carry 0 the loop copies, copy).
    * stI, tb, flp, emI, gI, SI, incF;
    * gI_gen, tkb, tk1_len, emI_len, gI_any, emI_c, tb_c, i_tt, i_tf, i_tn, i_f, i_fn, fixI, copy, incv, iter_formI, k3,
      si_e, si_e2, si_e3, cf_gI, cf_incF, incF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp625

namespace Found.Pnp626

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_snd cf_third)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf310 (cf_eq2)
open Found.Pnp238 (app_assoc' len_app')
open Found.Pnp241 (selE)
open Found.Pnp258 (tr_add)
open Found.Pnp611 (inc)
open Found.Pnp620 (sel_or)
open Found.Pnp622 (tk1 dp1)
open Found.Pnp624 (fz len_dp_le' k1)

def stI (o y : List Bool) (c : Bool) : List Bool := enc o (enc y (enc (tr (bitv c)) []))

def tb (y : List Bool) : List Bool := tr (bitv (beqL (tk 1 y) (tr 1)))
def flp (y : List Bool) : List Bool := selE (tr 1) fz (tb y).length 0
def emI (y c : List Bool) : List Bool := selE (tk 1 y) (flp y) c.length 0

def gI (z : List Bool) : List Bool :=
  enc (fE z ++ emI (fE (sE z)) (fE (sE (sE z)))) (enc (dp 1 (fE (sE z))) (enc (tk (fE (sE (sE z))).length (tb (fE (sE z)))) []))

theorem gI_gen (o y c : List Bool) :
    gI (enc o (enc y (enc c []))) = enc (o ++ emI y c) (enc (dp 1 y) (enc (tk c.length (tb y)) [])) := by
  show enc (fE (enc o (enc y (enc c []))) ++ emI (fE (sE (enc o (enc y (enc c []))))) (fE (sE (sE (enc o (enc y (enc c [])))))))
    (enc (dp 1 (fE (sE (enc o (enc y (enc c [])))))) (enc (tk (fE (sE (sE (enc o (enc y (enc c [])))))).length
      (tb (fE (sE (enc o (enc y (enc c []))))))) [])) = _
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]

theorem tkb (c : Bool) (y : List Bool) : Exists fun d => tk (tr (bitv c)).length (tb y) = tr (bitv d) := by
  cases c with
  | false =>
    refine ⟨false, ?_⟩
    show tk 0 (tr (bitv (beqL (tk 1 y) (tr 1)))) = tr (bitv false)
    cases beqL (tk 1 y) (tr 1) with
    | false => rfl
    | true => rfl
  | true =>
    refine ⟨beqL (tk 1 y) (tr 1), ?_⟩
    show tk 1 (tr (bitv (beqL (tk 1 y) (tr 1)))) = _
    cases beqL (tk 1 y) (tr 1) with
    | false => rfl
    | true => rfl

theorem tk1_len : forall y : List Bool, (tk 1 y).length <= 1
  | [] => Nat.zero_le 1
  | b :: y => by rw [tk1]; exact Nat.le_refl 1

theorem emI_len (y c : List Bool) : (emI y c).length <= 1 := by
  cases sel_or (tk 1 y) (flp y) c.length with
  | inl h => show (selE (tk 1 y) (flp y) c.length 0).length <= 1; rw [h]; exact tk1_len y
  | inr h =>
    show (selE (tk 1 y) (flp y) c.length 0).length <= 1
    rw [h]
    cases sel_or (tr 1) fz (tb y).length with
    | inl h' => show (selE (tr 1) fz (tb y).length 0).length <= 1; rw [h']; exact Nat.le_refl 1
    | inr h' => show (selE (tr 1) fz (tb y).length 0).length <= 1; rw [h']; exact Nat.le_refl 1

theorem gI_any (o y : List Bool) (c : Bool) :
    Exists fun d => gI (stI o y c) = stI (o ++ emI y (tr (bitv c))) (dp 1 y) d := by
  have ⟨d, hd⟩ := tkb c y
  refine ⟨d, ?_⟩
  show gI (enc o (enc y (enc (tr (bitv c)) []))) = _
  rw [gI_gen, hd]
  try rfl

theorem emI_c (b : Bool) (y c : List Bool) :
    emI (b :: y) c = selE [b] (selE (tr 1) fz (tr (bitv (beqL [b] (tr 1)))).length 0) c.length 0 := by
  show selE (tk 1 (b :: y)) (selE (tr 1) fz (tr (bitv (beqL (tk 1 (b :: y)) (tr 1)))).length 0) c.length 0 = _
  rw [tk1]

theorem tb_c (b : Bool) (y : List Bool) : tb (b :: y) = tr (bitv (beqL [b] (tr 1))) := by
  show tr (bitv (beqL (tk 1 (b :: y)) (tr 1))) = _
  rw [tk1]

theorem i_tt (o y : List Bool) : gI (stI o (true :: y) true) = stI (o ++ [false]) y true := by
  show gI (enc o (enc (true :: y) (enc (tr (bitv true)) []))) = _
  rw [gI_gen, emI_c, tb_c, dp1]
  try rfl

theorem i_tf (o y : List Bool) : gI (stI o (false :: y) true) = stI (o ++ [true]) y false := by
  show gI (enc o (enc (false :: y) (enc (tr (bitv true)) []))) = _
  rw [gI_gen, emI_c, tb_c, dp1]
  try rfl

theorem i_tn (o : List Bool) : gI (stI o [] true) = stI (o ++ [true]) [] false := by
  show gI (enc o (enc [] (enc (tr (bitv true)) []))) = _
  rw [gI_gen]
  try rfl

theorem i_f (o : List Bool) (b : Bool) (y : List Bool) : gI (stI o (b :: y) false) = stI (o ++ [b]) y false := by
  show gI (enc o (enc (b :: y) (enc (tr (bitv false)) []))) = _
  rw [gI_gen, emI_c, tb_c, dp1]
  cases b with
  | false => rfl
  | true => rfl

theorem i_fn (o : List Bool) : gI (stI o [] false) = stI o [] false := by
  show gI (enc o (enc [] (enc (tr (bitv false)) []))) = _
  rw [gI_gen]
  show enc (o ++ []) (enc [] (enc [] [])) = _
  rw [Found.Owf125.app_nil']
  try rfl

theorem fixI (o : List Bool) : forall i : Nat, iterL gI i (stI o [] false) = stI o [] false
  | 0 => rfl
  | i + 1 => by
    show iterL gI i (gI (stI o [] false)) = _
    rw [i_fn]
    exact fixI o i

/-- With carry 0 the loop copies the rest. -/
theorem copy : forall (y o : List Bool) (i : Nat), y.length <= i -> iterL gI i (stI o y false) = stI (o ++ y) [] false
  | [], o, i, _ => by
    rw [fixI]
    exact congrArg (fun t => stI t [] false) (Found.Owf125.app_nil' o).symm
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b :: y, o, i + 1, h => by
    show iterL gI i (gI (stI o (b :: y) false)) = stI (o ++ ([b] ++ y)) [] false
    rw [i_f, copy y (o ++ [b]) i (Nat.le_of_succ_le_succ h), app_assoc']

/-- With carry 1 the loop writes inc of the rest. -/
theorem incv : forall (y o : List Bool) (i : Nat), y.length + 1 <= i -> iterL gI i (stI o y true) = stI (o ++ inc y) [] false
  | _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | [], o, i + 1, _ => by
    show iterL gI i (gI (stI o [] true)) = stI (o ++ [true]) [] false
    rw [i_tn, fixI]
  | true :: y, o, i + 1, h => by
    show iterL gI i (gI (stI o (true :: y) true)) = stI (o ++ ([false] ++ inc y)) [] false
    rw [i_tt, incv y (o ++ [false]) i (Nat.le_of_succ_le_succ h), app_assoc']
  | false :: y, o, i + 1, h => by
    show iterL gI i (gI (stI o (false :: y) true)) = stI (o ++ ([true] ++ y)) [] false
    rw [i_tf, copy y (o ++ [true]) i (Nat.le_of_succ_le (Nat.le_of_succ_le_succ h)), app_assoc']

theorem iter_formI : forall (i : Nat) (o y : List Bool) (c : Bool),
    Exists fun o' => Exists fun y' => Exists fun c' => iterL gI i (stI o y c) = stI o' y' c' /\
      o'.length <= o.length + i /\ y'.length <= y.length
  | 0, o, y, c => ⟨o, y, c, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | i + 1, o, y, c => by
    have ⟨d, hd⟩ := gI_any o y c
    have ⟨o', y', c', e, h1, h2⟩ := iter_formI i (o ++ emI y (tr (bitv c))) (dp 1 y) d
    refine ⟨o', y', c', ?_, ?_, Nat.le_trans h2 (len_dp_le' 1 y)⟩
    · show iterL gI i (gI (stI o y c)) = _
      rw [hd]
      exact e
    · rw [len_app'] at h1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (emI_len _ _) _) i)
        (Nat.le_of_eq (k1 _ _)))

theorem k3 (X : Nat) : X + X + 2 + (X + X + 2 + (1 + 1 + 2 + 0)) = 4 * X + 8 := by lib_nat

def SI (z : List Bool) : Prop := Exists fun o => Exists fun y => Exists fun c => z = stI o y c

theorem si_e (z : List Bool) (h : SI z) : IsE z := by
  have ⟨o, y, c, hz⟩ := h
  exact ⟨o, _, hz⟩

theorem si_e2 (z : List Bool) (h : SI z) : IsE2 z := by
  have ⟨o, y, c, hz⟩ := h
  exact ⟨o, y, _, hz⟩

theorem si_e3 (z : List Bool) (h : SI z) : IsE3 z := by
  have ⟨o, y, c, hz⟩ := h
  exact ⟨o, y, _, [], hz⟩

theorem cf_gI : CompF SI gI := by
  have cO : CompF SI fE := cf_mono IsE SI fE cf_fst si_e
  have cY : CompF SI (fun z => fE (sE z)) := cf_mono IsE2 SI _ cf_snd si_e2
  have cC : CompF SI (fun z => fE (sE (sE z))) := cf_mono IsE3 SI _ cf_third si_e3
  have cT1 : CompF SI (fun z => tk 1 (fE (sE z))) := cf_tk2 SI (fun _ => tr 1) _ (cf_one SI) cY (fun _ => 1) (fun _ _ => rfl)
  have cTB : CompF SI (fun z => tb (fE (sE z))) := cf_eq2 SI _ _ cT1 (cf_one SI)
  have cTBL : CompF SI (fun z => tr (tb (fE (sE z))).length) :=
    cf_comp SI (fun _ => True) _ (fun y => tr y.length) cTB (cf_len _) (fun _ _ => True.intro)
  have cZ : CompF SI (fun _ => fz) :=
    cf_tk2 SI (fun _ => tr 1) (fun _ => enc (tr 1) []) (cf_one SI) (cf_cons2 SI _ _ (cf_one SI) (cf_nil SI))
      (fun _ => 1) (fun _ _ => rfl)
  have cF : CompF SI (fun z => flp (fE (sE z))) :=
    cf_selS SI (fun _ => tr 1) (fun _ => fz) (fun z => (tb (fE (sE z))).length) (fun _ => 0) (cf_one SI) cZ cTBL (cf_nil SI)
  have cCL : CompF SI (fun z => tr (fE (sE (sE z))).length) :=
    cf_comp SI (fun _ => True) _ (fun y => tr y.length) cC (cf_len _) (fun _ _ => True.intro)
  have cEm : CompF SI (fun z => emI (fE (sE z)) (fE (sE (sE z)))) :=
    cf_selS SI (fun z => tk 1 (fE (sE z))) (fun z => flp (fE (sE z))) (fun z => (fE (sE (sE z))).length) (fun _ => 0)
      cT1 cF cCL (cf_nil SI)
  have cD : CompF SI (fun z => dp 1 (fE (sE z))) := cf_dp2 SI (fun _ => tr 1) _ (cf_one SI) cY (fun _ => 1) (fun _ _ => rfl)
  have cN : CompF SI (fun z => tk (fE (sE (sE z))).length (tb (fE (sE z)))) :=
    cf_tk2 SI _ _ cC cTB (fun z => (fE (sE (sE z))).length) (fun z h => by
      have ⟨o, y, c, hz⟩ := h
      rw [hz]
      show fE (sE (sE (enc o (enc y (enc (tr (bitv c)) []))))) = tr (fE (sE (sE (enc o (enc y (enc (tr (bitv c)) [])))))).length
      rw [sE_enc, sE_enc, fE_enc, tr_len])
  exact cf_ext SI _ _ (cf_cons2 SI _ _ (cf_app2 SI _ _ cO cEm) (cf_cons2 SI _ _ cD (cf_cons2 SI _ _ cN (cf_nil SI))))
    (fun _ _ => rfl)

def incF (w : List Bool) : List Bool := fE (iterL gI (w.length + 1) (enc [] (enc w (enc (tr 1) []))))

theorem cf_incF : CompF (fun _ => True) incF := by
  have cI : CompF (fun _ => True) (fun w => iterL gI (w.length + 1) (enc [] (enc w (enc (tr 1) [])))) := by
    refine cf_iterG (fun _ => True) SI gI (fun w => enc [] (enc w (enc (tr 1) [])))
      (fun w => tr w.length ++ tr 1) (fun w => w.length + 1) cf_gI
      (cf_cons2 _ _ _ (cf_nil _) (cf_cons2 _ _ _ (cf_id _) (cf_cons2 _ _ _ (cf_one _) (cf_nil _))))
      (cf_app2 _ _ _ (cf_len _) (cf_one _)) (fun w _ => tr_add w.length 1)
      (.add (.mul (.c 4) .x) (.c 8)) ?_
    intro w _ i hi
    have ⟨o', y', c', e, h1, h2⟩ := iter_formI i [] w true
    show SI (iterL gI i (stI [] w true)) /\ (iterL gI i (stI [] w true)).length <= 4 * w.length + 8
    rw [e]
    refine ⟨⟨o', y', c', rfl⟩, ?_⟩
    have ha : o'.length <= w.length :=
      Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_of_lt_succ hi))
    have hc : (tr (bitv c')).length <= 1 := by
      cases c' with
      | false => exact Nat.zero_le 1
      | true => exact Nat.le_refl 1
    show (enc o' (enc y' (enc (tr (bitv c')) []))).length <= _
    rw [enc_len, enc_len, enc_len, ← k3]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hc hc) 2) _))
  exact cf_comp (fun _ => True) IsE _ fE cI cf_fst (fun w _ => by
    have ⟨o', y', c', e, _⟩ := iter_formI (w.length + 1) [] w true
    show IsE (iterL gI (w.length + 1) (stI [] w true))
    rw [e]
    exact ⟨o', _, rfl⟩)

/-- The value: inc w. -/
theorem incF_val (w : List Bool) : incF w = inc w := by
  show fE (iterL gI (w.length + 1) (stI [] w true)) = _
  rw [incv w [] (w.length + 1) (Nat.le_refl _)]
  exact fE_enc _ _

end Found.Pnp626
#print axioms Found.Pnp626.gI_gen
#print axioms Found.Pnp626.tkb
#print axioms Found.Pnp626.tk1_len
#print axioms Found.Pnp626.emI_len
#print axioms Found.Pnp626.gI_any
#print axioms Found.Pnp626.emI_c
#print axioms Found.Pnp626.tb_c
#print axioms Found.Pnp626.i_tt
#print axioms Found.Pnp626.i_tf
#print axioms Found.Pnp626.i_tn
#print axioms Found.Pnp626.i_f
#print axioms Found.Pnp626.i_fn
#print axioms Found.Pnp626.fixI
#print axioms Found.Pnp626.copy
#print axioms Found.Pnp626.incv
#print axioms Found.Pnp626.iter_formI
#print axioms Found.Pnp626.k3
#print axioms Found.Pnp626.si_e
#print axioms Found.Pnp626.si_e2
#print axioms Found.Pnp626.si_e3
#print axioms Found.Pnp626.cf_gI
#print axioms Found.Pnp626.cf_incF
#print axioms Found.Pnp626.incF_val
