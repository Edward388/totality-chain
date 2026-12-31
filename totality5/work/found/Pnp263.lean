/-
  T330 piece 263. found/Pnp263 -- the clocked universal acceptance with the code and the input
  given separately (route V2a: material for the nondeterministic time hierarchy).

  On w = enc (1^t) (enc c y) for arbitrary strings c and y, the lenient interpreter (Pnp257)
  runs the code c on the input y (register 13) for t steps from 13 + |c| + 4 registers; the
  acceptance list accF w is [1] when the final code begins with 1 1 and register 16 begins
  with 1, and [] otherwise. It is computed on all such w, and when c is the code of a program M
  that ends within t steps on y (Runs and Inside), its first bit is the output bit of M.
    * UR2, cU, yU, st0U, finU, sumU, accF;
    * st0U_val, finU_shape, finU_sl, finU_rr, cf_finU, cf_accF;
    * acc_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp259

namespace Found.Pnp263

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg run)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_ext cf_id)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Pnp21 (Runs)
open Found.Owf4 (outBit)
open Found.Pnp238 (encP)
open Found.Pnp239 (St nthR runD)
open Found.Pnp241 (selE sel_le sel_gt tk0)
open Found.Pnp242 (dropI)
open Found.Pnp243 (encR RR readF cf_read read_val)
open Found.Pnp245 (nth_end)
open Found.Pnp246 (SE rE se_vals)
open Found.Pnp252 (rs0 encR_rs0 len_rs0)
open Found.Pnp253 (trk tr_app3 twoT_eq len17)
open Found.Pnp255 (SL codeL cf_codeL sl_vals cf_rL)
open Found.Pnp256 (zS)
open Found.Pnp257 (RL runL runL_val cf_runL iter_shape runL_SE)
open Found.Pnp258 (tr_add)
open Found.Pnp259 (eqv0 pc_bound run_len codeL_SE lt16)

def UR2 (w : List Bool) : Prop :=
  Exists fun t : Nat => Exists fun c : List Bool => Exists fun y : List Bool => w = enc (tr t) (enc c y)

def tU (w : List Bool) : List Bool := fE w
def cU (w : List Bool) : List Bool := fE (sE w)
def yU (w : List Bool) : List Bool := sE (sE w)
def mU (w : List Bool) : Nat := (cU w).length + 3
def st0U (w : List Bool) : List Bool :=
  enc (tr 0) (enc (cU w) (tr 26 ++ enc (yU w) ((tr (cU w).length ++ tr 3) ++ (tr (cU w).length ++ tr 3))))
def finU (w : List Bool) : List Bool := runL (enc (tU w) (st0U w))
def hbU (w : List Bool) : List Bool := tk 2 (codeL (finU w))
def r1U (w : List Bool) : List Bool := tk 1 (readF (enc (tr 16) (rE (finU w))))
def sumU (w : List Bool) : Nat := lead (hbU w) + lead (r1U w)
def accF (w : List Bool) : List Bool := selE [] (tr 1) (sumU w) 2

theorem sum_eqU (w : List Bool) : sumU w = lead (hbU w) + lead (r1U w) := rfl

section
variable (t : Nat) (c y : List Bool)

def wU : List Bool := enc (tr t) (enc c y)

theorem tU_val : tU (wU t c y) = tr t := fE_enc _ _
theorem cU_val : cU (wU t c y) = c := by
  show fE (sE (enc (tr t) (enc c y))) = c
  rw [sE_enc, fE_enc]
theorem yU_val : yU (wU t c y) = y := by
  show sE (sE (enc (tr t) (enc c y))) = y
  rw [sE_enc, sE_enc]

theorem st0U_val : st0U (wU t c y) = zS 0 c (rs0 y (c.length + 3)) := by
  show enc (tr 0) (enc (cU (wU t c y)) (tr 26 ++ enc (yU (wU t c y))
    ((tr (cU (wU t c y)).length ++ tr 3) ++ (tr (cU (wU t c y)).length ++ tr 3)))) =
    enc (tr 0) (enc c (encR (rs0 y (c.length + 3))))
  rw [cU_val, yU_val, encR_rs0, tr_app3, twoT_eq]
  rfl

theorem len_cU : c.length < (rs0 y (c.length + 3)).length := by
  rw [len_rs0, len17]
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 16)) _

theorem finU_val : finU (wU t c y) = iterL Found.Pnp257.stepSL t (zS 0 c (rs0 y (c.length + 3))) := by
  show runL (enc (tU (wU t c y)) (st0U (wU t c y))) = _
  rw [tU_val, st0U_val, runL_val]

theorem finU_shape : Exists fun pc' : Nat => Exists fun rs' : List (List Bool) =>
    finU (wU t c y) = zS pc' c rs' /\ rs'.length = (rs0 y (c.length + 3)).length := by
  have ⟨pc', rs', h1, _, h3, _⟩ := iter_shape c t (0 + c.length) 0 (rs0 y (c.length + 3))
    (Nat.zero_le _) (Nat.le_add_left _ _) (len_cU c y)
  exact Exists.intro pc' (Exists.intro rs' (And.intro ((finU_val t c y).trans h1) h3))

end

theorem ur2_isE (w : List Bool) (h : UR2 w) : IsE w :=
  match h with
  | Exists.intro t (Exists.intro _ (Exists.intro _ hw)) => Exists.intro (tr t) (Exists.intro _ hw)

theorem ur2_isE2 (w : List Bool) (h : UR2 w) : IsE (sE w) :=
  match h with
  | Exists.intro t (Exists.intro c (Exists.intro y hw)) => by
    rw [hw, sE_enc]; exact Exists.intro c (Exists.intro y rfl)

theorem finU_sl (w : List Bool) (h : UR2 w) : SL (finU w) :=
  match h with
  | Exists.intro t (Exists.intro c (Exists.intro y hw)) => by
    have ⟨pc', rs', h1, h2⟩ := finU_shape t c y
    have e : finU w = finU (wU t c y) := by rw [hw]; rfl
    rw [e, h1]
    refine Exists.intro pc' (Exists.intro c (Exists.intro rs' (And.intro ?_ rfl)))
    rw [h2]; exact len_cU c y

theorem finU_rr (w : List Bool) (h : UR2 w) : RR (enc (tr 16) (rE (finU w))) :=
  match h with
  | Exists.intro t (Exists.intro c (Exists.intro y hw)) => by
    have ⟨pc', rs', h1, h2⟩ := finU_shape t c y
    have e : finU w = finU (wU t c y) := by rw [hw]; rfl
    rw [e, h1]
    have e2 : rE (zS pc' c rs') = encR rs' := (sl_vals pc' c rs').2.2
    rw [e2]
    refine Exists.intro 16 (Exists.intro rs' (And.intro ?_ rfl))
    rw [h2, len_rs0]
    exact lt16 _

theorem cf_st0U : CompF UR2 st0U := by
  have cS : CompF UR2 sE := cf_mono IsE UR2 sE cf_drop ur2_isE
  have cC : CompF UR2 cU := cf_comp UR2 IsE sE fE cS cf_fst ur2_isE2
  have cY : CompF UR2 yU := cf_comp UR2 IsE sE sE cS cf_drop ur2_isE2
  have cL : CompF UR2 (fun w => tr (cU w).length ++ tr 3) :=
    cf_app2 _ _ _ (cf_comp _ (fun _ => True) cU (fun y => tr y.length) cC (cf_len _) (fun _ _ => True.intro)) (trk _ 3)
  have cB := cf_app2 _ _ _ cL cL
  have cR := cf_app2 _ _ _ (trk UR2 26) (cf_cons2 _ yU _ cY cB)
  exact cf_cons2 _ _ _ (trk _ 0) (cf_cons2 _ cU _ cC cR)

theorem rl_st0U (w : List Bool) (h : UR2 w) : RL (enc (tU w) (st0U w)) :=
  match h with
  | Exists.intro t (Exists.intro c (Exists.intro y hw)) => by
    have e : enc (tU w) (st0U w) = enc (tU (wU t c y)) (st0U (wU t c y)) := by rw [hw]; rfl
    rw [e, tU_val, st0U_val]
    exact Exists.intro t (Exists.intro 0 (Exists.intro c (Exists.intro (rs0 y (c.length + 3))
      (And.intro (len_cU c y) rfl))))

theorem cf_finU : CompF UR2 finU :=
  cf_comp UR2 RL (fun w => enc (tU w) (st0U w)) runL
    (cf_cons2 UR2 tU st0U (cf_mono IsE UR2 fE cf_fst ur2_isE) cf_st0U) cf_runL rl_st0U

theorem cf_hbU : CompF UR2 hbU := by
  have cCode : CompF UR2 (fun w => codeL (finU w)) := cf_comp UR2 SL finU codeL cf_finU cf_codeL finU_sl
  exact cf_tk2 _ (fun _ => tr 2) _ (trk _ 2) cCode (fun _ => 2) (fun _ _ => rfl)

theorem cf_r1U : CompF UR2 r1U := by
  have cRE : CompF UR2 (fun w => rE (finU w)) := cf_comp UR2 SL finU rE cf_finU cf_rL finU_sl
  have cRd : CompF UR2 (fun w => readF (enc (tr 16) (rE (finU w)))) :=
    cf_comp UR2 RR (fun w => enc (tr 16) (rE (finU w))) readF (cf_cons2 _ _ _ (trk _ 16) cRE) cf_read finU_rr
  exact cf_tk2 _ (fun _ => tr 1) _ (cf_one _) cRd (fun _ => 1) (fun _ _ => rfl)

theorem cf_sumU : CompF UR2 (fun w => tr (sumU w)) := by
  have c1 : CompF UR2 (fun w => tr (lead (hbU w))) :=
    cf_comp UR2 (fun _ => True) hbU (fun y => tr (lead y)) cf_hbU (cf_lead _) (fun _ _ => True.intro)
  have c2 : CompF UR2 (fun w => tr (lead (r1U w))) :=
    cf_comp UR2 (fun _ => True) r1U (fun y => tr (lead y)) cf_r1U (cf_lead _) (fun _ _ => True.intro)
  exact cf_ext UR2 (fun w => tr (lead (hbU w)) ++ tr (lead (r1U w))) (fun w => tr (sumU w))
    (cf_app2 _ _ _ c1 c2) (fun w _ => by rw [sum_eqU]; exact (tr_add _ _).symm)

theorem cf_accF : CompF UR2 accF := by
  have h : CompF UR2 (fun w => selE [] (tr 1) (sumU w) 2) :=
    cf_selS _ (fun _ => []) (fun _ => tr 1) sumU (fun _ => 2) (cf_nil _) (cf_one _) cf_sumU (trk _ 2)
  exact h

theorem sel_acc (s : Nat) : forall v : List Bool, s = 2 + lead (tk 1 v) ->
    outBit (selE [] (tr 1) s 2) = outBit v
  | [], h => by
    rw [h]; show outBit (selE [] (tr 1) 2 2) = _; rw [sel_le _ _ 2 2 (Nat.le_refl 2)]
  | false :: u, h => by
    have e : tk 1 (false :: u) = [false] := by show false :: tk 0 u = [false]; rw [tk0]
    rw [h, e]; show outBit (selE [] (tr 1) 2 2) = _; rw [sel_le _ _ 2 2 (Nat.le_refl 2)]; rfl
  | true :: u, h => by
    have e : tk 1 (true :: u) = [true] := by show true :: tk 0 u = [true]; rw [tk0]
    rw [h, e]; show outBit (selE [] (tr 1) 3 2) = _; rw [sel_gt _ _ 3 2 (Nat.lt_succ_self 2)]; rfl

/-- When M ends within t steps on y, the acceptance bit is the output bit of M. -/
theorem acc_val (M : List Ins) (y : List Bool) (t N : Nat) (yy : Nat -> List Bool)
    (hr : Runs M N 0 (inpR y) M.length yy) (hin : Inside M N (Cfg.mk 0 (inpR y))) (hN : N <= t) :
    outBit (accF (wU t (encP M) y)) = outBit (yy 16) := by
  let m := (encP M).length + 3
  let s0 : St := (0, rs0 y m)
  have hl : (encP M).length < s0.2.length := len_cU (encP M) y
  have hpc : forall j, j < t -> (runD M j s0).1 <= M.length := fun j _ =>
    Nat.le_trans (Nat.le_of_eq (eqv0 M y m j).1.symm) (pc_bound M y N yy hr hin j)
  have hfin : finU (wU t (encP M) y) = SE (runD M t s0).1 M (runD M t s0).2 := by
    rw [finU_val]
    exact runL_SE M t s0 hl hpc
  have hstay := Found.Pnp85.run_stay M N t hN _ yy hr
  have hE := eqv0 M y m t
  have hpcT : (runD M t s0).1 = M.length := hE.1.symm.trans hstay.1
  have h16 : nthR (runD M t s0).2 16 = yy 16 := (hE.2 16).symm.trans (hstay.2 16)
  have hlen : 16 < (runD M t s0).2.length := by
    rw [run_len M t s0 hl]
    show 16 < (rs0 y m).length
    rw [len_rs0]
    exact lt16 _
  have hhb : lead (hbU (wU t (encP M) y)) = 2 := by
    show lead (tk 2 (codeL (finU (wU t (encP M) y)))) = 2
    rw [hfin, codeL_SE _ M _ (Nat.le_of_eq hpcT), hpcT, (nth_end M).2]
    rfl
  have hr1 : r1U (wU t (encP M) y) = tk 1 (yy 16) := by
    show tk 1 (readF (enc (tr 16) (rE (finU (wU t (encP M) y))))) = _
    have hv := se_vals (runD M t s0).1 M (runD M t s0).2 (Nat.le_of_eq hpcT)
    rw [hfin, hv.2.2.1, read_val 16 _ hlen, h16]
  have hs : sumU (wU t (encP M) y) = 2 + lead (tk 1 (yy 16)) := by
    rw [sum_eqU, hhb, hr1]
  exact sel_acc _ (yy 16) hs

end Found.Pnp263

#print axioms Found.Pnp263.st0U_val
#print axioms Found.Pnp263.finU_val
#print axioms Found.Pnp263.finU_shape
#print axioms Found.Pnp263.finU_sl
#print axioms Found.Pnp263.finU_rr
#print axioms Found.Pnp263.cf_st0U
#print axioms Found.Pnp263.cf_finU
#print axioms Found.Pnp263.cf_hbU
#print axioms Found.Pnp263.cf_r1U
#print axioms Found.Pnp263.cf_sumU
#print axioms Found.Pnp263.cf_accF
#print axioms Found.Pnp263.sel_acc
#print axioms Found.Pnp263.acc_val
#print axioms Found.Pnp263.sum_eqU
#print axioms Found.Pnp263.tU_val
#print axioms Found.Pnp263.cU_val
#print axioms Found.Pnp263.yU_val
#print axioms Found.Pnp263.len_cU
#print axioms Found.Pnp263.ur2_isE
#print axioms Found.Pnp263.ur2_isE2
#print axioms Found.Pnp263.rl_st0U
