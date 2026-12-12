/-
  T330 piece 259. found/Pnp259 -- the diagonal bit disagrees with every decider within its
  time (route W, W3 step U4 (f)).

  Let D decide L within pe e |x| steps (Owf4.DecRM) and let pe e <= pe A. On the input
  x = 1^k 0 (encP D) pad with k = |encP D|, the diagonal reads the code of D, the run of D on x
  stays within the program (Inside, then the end), so the lenient interpreter follows it
  (Pnp257.runL_SE); after pe A |x| >= N steps the counter is at the end and register 16 holds
  the output of D. The diagonal bit is its negation.
    * dp_tr, cE_val, xD;
    * eqv0, pc_bound, run_len, codeL_SE;
    * diag_val: outBit (dgF A x) = !(L x); diag_ne: L differs from the diagonal language.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp258
import found.Pnp85
import found.Owf4

namespace Found.Pnp259

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg nthI run Eqv run_eqv)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf308 (lead)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Pnp21 (Runs)
open Found.Owf4 (DecRM outBit)
open Found.Pnp238 (unC encP app_assoc')
open Found.Pnp239 (St nthR runD stepD toC run_toC eqv_trans)
open Found.Pnp240 (dp0)
open Found.Pnp241 (selE sel_le sel_gt tk0)
open Found.Pnp242 (dropI)
open Found.Pnp243 (encR readF read_val)
open Found.Pnp244 (tk_app)
open Found.Pnp245 (nth_lt nth_end)
open Found.Pnp246 (SE rE pcE pE se_vals)
open Found.Pnp247 (lead_unC)
open Found.Pnp252 (rs0 nth_rs0 len_rs0)
open Found.Pnp253 (len17)
open Found.Pnp254 (fetchL_val)
open Found.Pnp255 (codeL)
open Found.Pnp257 (runL runL_val runL_SE len_step)
open Found.Pnp258 (cE mD st0 st0_val finD sumN hbF r1F sum_eq dgF)

theorem dp_tr : forall (k : Nat) (l : List Bool), dp k (tr k ++ l) = l
  | 0, l => dp0 l
  | k + 1, l => dp_tr k l

def xD (D : List Ins) (pad : List Bool) : List Bool := unC (encP D).length ++ (encP D ++ pad)

theorem cE_val (D : List Ins) (pad : List Bool) : cE (xD D pad) = encP D := by
  have hl : lead (xD D pad) = (encP D).length := lead_unC _ _
  show tk (lead (xD D pad)) (dp 1 (dp (lead (xD D pad)) (xD D pad))) = _
  rw [hl]
  show tk (encP D).length (dp 1 (dp (encP D).length ((tr (encP D).length ++ [false]) ++ (encP D ++ pad)))) = _
  rw [app_assoc', dp_tr]
  show tk (encP D).length (dp 0 (encP D ++ pad)) = _
  rw [dp0, tk_app]

theorem eqv0 (D : List Ins) (x : List Bool) (m : Nat) (j : Nat) :
    Eqv (run D j (Cfg.mk 0 (inpR x))) (toC (runD D j (0, rs0 x m))) := by
  have h0 : Eqv (Cfg.mk 0 (inpR x)) (toC (0, rs0 x m)) :=
    And.intro rfl (fun i => (nth_rs0 x m i).symm)
  exact eqv_trans _ _ _ (run_eqv D j _ _ h0) (run_toC D j _)

theorem pc_bound (D : List Ins) (x : List Bool) (N : Nat) (y : Nat -> List Bool)
    (hr : Runs D N 0 (inpR x) D.length y) (hin : Inside D N (Cfg.mk 0 (inpR x))) (j : Nat) :
    (run D j (Cfg.mk 0 (inpR x))).pc <= D.length := by
  cases Nat.lt_or_ge j N with
  | inl h =>
    have ⟨i, hi⟩ := hin j h
    exact Nat.le_of_lt (nth_lt D _ i hi)
  | inr h => exact Nat.le_of_eq (Found.Pnp85.run_stay D N j h _ y hr).1

theorem run_len (P : List Ins) : forall (i : Nat) (s : St), (encP P).length < s.2.length ->
    (runD P i s).2.length = s.2.length
  | 0, _, _ => rfl
  | i + 1, s, h => by
    have e := len_step P s h
    show (runD P i (stepD P s)).2.length = _
    rw [run_len P i (stepD P s) (by rw [e]; exact h), e]

theorem codeL_SE (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    codeL (SE pc P rs) = encP (dropI pc P) := by
  show Found.Pnp254.fetchL (enc (pcE (SE pc P rs)) (pE (SE pc P rs))) = _
  rw [(se_vals pc P rs h).1, (se_vals pc P rs h).2.1]
  exact fetchL_val pc P h

theorem lt16 (a : Nat) : 16 < 13 + (a + 3 + 1) := by
  rw [len17]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 _)

theorem sel_out (s : Nat) : forall v : List Bool, s = 2 + lead (tk 1 v) ->
    outBit (selE (tr 1) [] s 2) = !(outBit v)
  | [], h => by
    rw [h]; show outBit (selE (tr 1) [] 2 2) = _; rw [sel_le _ _ 2 2 (Nat.le_refl 2)]; rfl
  | false :: t, h => by
    have e : tk 1 (false :: t) = [false] := by show false :: tk 0 t = [false]; rw [tk0]
    rw [h, e]; show outBit (selE (tr 1) [] 2 2) = _; rw [sel_le _ _ 2 2 (Nat.le_refl 2)]; rfl
  | true :: t, h => by
    have e : tk 1 (true :: t) = [true] := by show true :: tk 0 t = [true]; rw [tk0]
    rw [h, e]; show outBit (selE (tr 1) [] 3 2) = _; rw [sel_gt _ _ 3 2 (Nat.lt_succ_self 2)]; rfl

theorem diag_val (D : List Ins) (e : PE) (L : List Bool -> Bool) (hD : DecRM D e L) (A : PE)
    (hA : forall n, pe e n <= pe A n) (pad : List Bool) :
    outBit (dgF A (xD D pad)) = !(L (xD D pad)) := by
  let x := xD D pad
  have ⟨N, y, hN, hr, hin, hout⟩ := hD x
  let m := mD x
  let s0 : St := (0, rs0 x m)
  let t := pe A x.length
  have hNt : N <= t := Nat.le_trans hN (hA _)
  have hc : cE x = encP D := cE_val D pad
  have hm : m = (encP D).length + 3 := by show (cE x).length + 3 = _; rw [hc]
  have hl : (encP D).length < s0.2.length := by
    show (encP D).length < (rs0 x m).length
    rw [len_rs0, hm, len17]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 16)) _
  have hpc : forall j, j < t -> (runD D j s0).1 <= D.length := fun j _ =>
    Nat.le_trans (Nat.le_of_eq (eqv0 D x m j).1.symm) (pc_bound D x N y hr hin j)
  have hfin : finD A x = SE (runD D t s0).1 D (runD D t s0).2 := by
    show runL (enc (tr (pe A x.length)) (st0 x)) = _
    rw [runL_val, st0_val, hc]
    exact runL_SE D t s0 hl hpc
  have hstay := Found.Pnp85.run_stay D N t hNt _ y hr
  have hE := eqv0 D x m t
  have hpcT : (runD D t s0).1 = D.length := hE.1.symm.trans hstay.1
  have h16 : nthR (runD D t s0).2 16 = y 16 := (hE.2 16).symm.trans (hstay.2 16)
  have hlen : 16 < (runD D t s0).2.length := by
    rw [run_len D t s0 hl]
    show 16 < (rs0 x m).length
    rw [len_rs0]
    exact lt16 _
  have hhb : lead (hbF A x) = 2 := by
    show lead (tk 2 (codeL (finD A x))) = 2
    rw [hfin, codeL_SE _ D _ (Nat.le_of_eq hpcT), hpcT, (nth_end D).2]
    rfl
  have hr1 : r1F A x = tk 1 (y 16) := by
    show tk 1 (readF (enc (tr 16) (rE (finD A x)))) = _
    have hv := se_vals (runD D t s0).1 D (runD D t s0).2 (Nat.le_of_eq hpcT)
    rw [hfin, hv.2.2.1, read_val 16 _ hlen, h16]
  have hs : sumN A x = 2 + lead (tk 1 (y 16)) := by
    rw [sum_eq, hhb, hr1]
  rw [<- hout]
  exact sel_out (sumN A x) (y 16) hs

theorem not_self (b : Bool) : b = !b -> False := by
  cases b with
  | false => intro h; cases h
  | true => intro h; cases h

theorem diag_ne (D : List Ins) (e : PE) (L : List Bool -> Bool) (hD : DecRM D e L) (A : PE)
    (hA : forall n, pe e n <= pe A n) (pad : List Bool) :
    L (xD D pad) = outBit (dgF A (xD D pad)) -> False := fun h =>
  not_self _ (h.trans (diag_val D e L hD A hA pad))

end Found.Pnp259

#print axioms Found.Pnp259.dp_tr
#print axioms Found.Pnp259.cE_val
#print axioms Found.Pnp259.eqv0
#print axioms Found.Pnp259.pc_bound
#print axioms Found.Pnp259.run_len
#print axioms Found.Pnp259.codeL_SE
#print axioms Found.Pnp259.lt16
#print axioms Found.Pnp259.sel_out
#print axioms Found.Pnp259.diag_val
#print axioms Found.Pnp259.not_self
#print axioms Found.Pnp259.diag_ne
