/-
  T330 piece 254. found/Pnp254 -- a lenient instruction skip, computed on every string (route W,
  W3 step U4 (a): the diagonal reads arbitrary inputs, so the interpreter must be computed on
  strings that are not program codes).

  skipE is the selection of Pnp241 written as a function on all strings; on an instruction code
  it is skipI (skip_sel), it never makes a string longer, and it is computed with any domain.
  Iterating it pc times gives the lenient fetch, equal to Pnp242.fetchF on program codes.
    * skipE, skipE_enc, sel0, len_sel0, len_skipE, cf_skipE;
    * iterE_len, iterE_val, FL, fetchL, fetchL_val, cf_fetchL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp251

namespace Found.Pnp254

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_id)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_one)
open Found.Owf275 (cf_dp2 cf_tk2)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead)
open Found.Owf229 (cf_iterG)
open Found.Pnp238 (encI encP)
open Found.Pnp240 (cf_ru2)
open Found.Pnp241 (selE sel_le sel_gt skip_sel skip_enc wF aF bF cF r4 bitA bitB cf_r4)
open Found.Pnp242 (dropI len_enc)
open Found.Pnp246 (dp_len ru2_len)

def skipE (z : List Bool) : List Bool := selE (selE (bF z) (cF z) (bitB z) 0) (aF z) (bitA z) 0

theorem skipE_enc (i : Ins) (rest : List Bool) : skipE (encI i ++ rest) = rest :=
  (skip_sel _ (Exists.intro i (Exists.intro rest rfl))).symm.trans (skip_enc i rest)

theorem sel0 (X Y : List Bool) : forall x : Nat, selE X Y x 0 = X \/ selE X Y x 0 = Y
  | 0 => Or.inl (sel_le X Y 0 0 (Nat.le_refl 0))
  | x + 1 => Or.inr (sel_gt X Y (x + 1) 0 (Nat.zero_lt_succ x))

theorem len_sel0 (X Y : List Bool) (x n : Nat) (hX : X.length <= n) (hY : Y.length <= n) :
    (selE X Y x 0).length <= n := by
  cases sel0 X Y x with
  | inl h => rw [h]; exact hX
  | inr h => rw [h]; exact hY

theorem len_wF (z : List Bool) : (wF z).length <= z.length :=
  Nat.le_trans (dp_len 1 _) (dp_len 1 _)

theorem len_aF (z : List Bool) : (aF z).length <= z.length := Nat.le_trans (ru2_len _) (len_wF z)

theorem len_bF (z : List Bool) : (bF z).length <= z.length := Nat.le_trans (dp_len 1 _) (len_aF z)

theorem len_cF (z : List Bool) : (cF z).length <= z.length :=
  Nat.le_trans (ru2_len _) (Nat.le_trans (ru2_len _) (Nat.le_trans (ru2_len _) (Nat.le_trans (ru2_len _) (len_wF z))))

theorem len_skipE (z : List Bool) : (skipE z).length <= z.length :=
  len_sel0 _ _ _ _ (len_sel0 _ _ _ _ (len_bF z) (len_cF z)) (len_aF z)

theorem cf_skipE (Q : List Bool -> Prop) : CompF Q skipE := by
  have c1 : CompF Q (fun z => dp 1 z) :=
    cf_dp2 Q (fun _ => tr 1) (fun z => z) (cf_one Q) (cf_id Q) (fun _ => 1) (fun _ _ => rfl)
  have cW : CompF Q wF :=
    cf_dp2 Q (fun _ => tr 1) (fun z => dp 1 z) (cf_one Q) c1 (fun _ => 1) (fun _ _ => rfl)
  have cA : CompF Q aF := cf_comp Q (fun _ => True) wF _ cW (cf_ru2 _) (fun _ _ => True.intro)
  have cB : CompF Q bF := cf_dp2 Q (fun _ => tr 1) aF (cf_one Q) cA (fun _ => 1) (fun _ _ => rfl)
  have cC : CompF Q cF := cf_comp Q (fun _ => True) wF r4 cW cf_r4 (fun _ _ => True.intro)
  have t1 : CompF Q (fun z => tk 1 z) :=
    cf_tk2 Q (fun _ => tr 1) (fun z => z) (cf_one Q) (cf_id Q) (fun _ => 1) (fun _ _ => rfl)
  have t2 : CompF Q (fun z => tk 1 (dp 1 z)) :=
    cf_tk2 Q (fun _ => tr 1) (fun z => dp 1 z) (cf_one Q) c1 (fun _ => 1) (fun _ _ => rfl)
  have cbA : CompF Q (fun z => tr (bitA z)) :=
    cf_comp Q (fun _ => True) _ (fun y => tr (lead y)) t1 (cf_lead _) (fun _ _ => True.intro)
  have cbB : CompF Q (fun z => tr (bitB z)) :=
    cf_comp Q (fun _ => True) _ (fun y => tr (lead y)) t2 (cf_lead _) (fun _ _ => True.intro)
  have c0 : CompF Q (fun _ => tr 0) := cf_nil Q
  have inner : CompF Q (fun z => selE (bF z) (cF z) (bitB z) 0) :=
    cf_selS Q bF cF bitB (fun _ => 0) cB cC cbB c0
  exact cf_selS Q (fun z => selE (bF z) (cF z) (bitB z) 0) aF bitA (fun _ => 0) inner cA cbA c0

theorem iterE_len : forall (i : Nat) (c : List Bool), (iterL skipE i c).length <= c.length
  | 0, _ => Nat.le_refl _
  | i + 1, c => Nat.le_trans (iterE_len i (skipE c)) (len_skipE c)

theorem iterE_val : forall (n : Nat) (P : List Ins), n <= P.length -> iterL skipE n (encP P) = encP (dropI n P)
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, i :: P, h => by
    show iterL skipE n (skipE (encI i ++ encP P)) = encP (dropI n P)
    rw [skipE_enc]
    exact iterE_val n P (Nat.le_of_succ_le_succ h)

def FL (z : List Bool) : Prop := Exists fun pc : Nat => Exists fun c : List Bool => z = enc (tr pc) c

def fetchL (z : List Bool) : List Bool := iterL skipE (fE z).length (sE z)

theorem fetchL_val (pc : Nat) (P : List Ins) (h : pc <= P.length) :
    fetchL (enc (tr pc) (encP P)) = encP (dropI pc P) := by
  show iterL skipE (fE (enc (tr pc) (encP P))).length (sE (enc (tr pc) (encP P))) = _
  rw [fE_enc, sE_enc, tr_len]
  exact iterE_val pc P h

theorem fetchL_len (pc : Nat) (c : List Bool) : (fetchL (enc (tr pc) c)).length <= c.length := by
  show (iterL skipE (fE (enc (tr pc) c)).length (sE (enc (tr pc) c))).length <= _
  rw [fE_enc, sE_enc]
  exact iterE_len _ c

theorem fl_isE (z : List Bool) (h : FL z) : IsE z :=
  match h with
  | Exists.intro pc (Exists.intro c hc) => Exists.intro (tr pc) (Exists.intro c hc)

theorem cf_fetchL : CompF FL fetchL := by
  refine cf_iterG FL (fun _ => True) skipE sE fE (fun z => (fE z).length) (cf_skipE _)
    (cf_mono IsE FL sE cf_drop fl_isE) (cf_mono IsE FL fE cf_fst fl_isE) ?_ .x ?_
  · intro z hz
    have ⟨pc, c, he⟩ := hz
    rw [he, fE_enc, tr_len]
  · intro z hz i _
    have ⟨pc, c, he⟩ := hz
    rw [he, sE_enc]
    exact And.intro True.intro (Nat.le_trans (iterE_len i c) (len_enc (tr pc) c))

end Found.Pnp254

#print axioms Found.Pnp254.skipE_enc
#print axioms Found.Pnp254.sel0
#print axioms Found.Pnp254.len_sel0
#print axioms Found.Pnp254.len_skipE
#print axioms Found.Pnp254.cf_skipE
#print axioms Found.Pnp254.iterE_len
#print axioms Found.Pnp254.iterE_val
#print axioms Found.Pnp254.fetchL_val
#print axioms Found.Pnp254.fetchL_len
#print axioms Found.Pnp254.cf_fetchL
#print axioms Found.Pnp254.len_wF
#print axioms Found.Pnp254.len_aF
#print axioms Found.Pnp254.len_bF
#print axioms Found.Pnp254.len_cF
#print axioms Found.Pnp254.fl_isE
