/-
  T330 piece 282. found/Pnp282 -- the exponential hierarchy for large inputs (route W, step W4c).

  DecAt D T L x: D decides L at the one input x within T |x| steps. The diagonal value
  (Pnp280.diag_valG) needs this only at x = xD D pad, and pad is free; with pad = 1^n0 the input
  has length at least n0. So no register program decides LX (Pnp281) within 2^|x| steps on all
  inputs of length at least n0, for any n0 (lx_out_large). This absorbs the finitely many short
  inputs in the reduction of W4c.
    * DecAt, len_app_ge, xD_len, diag_valA, lx_out_large.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp281

namespace Found.Pnp282

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk)
open Found.Owf308 (lead)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Pnp21 (Runs)
open Found.Owf4 (outBit)
open Found.Owf147 (tr_len)
open Found.Pnp238 (encP)
open Found.Pnp239 (St nthR runD)
open Found.Pnp243 (readF read_val)
open Found.Pnp245 (nth_end)
open Found.Pnp246 (SE rE se_vals)
open Found.Pnp252 (rs0 len_rs0)
open Found.Pnp253 (len17)
open Found.Pnp255 (codeL)
open Found.Pnp257 (runL runL_val runL_SE)
open Found.Pnp258 (cE mD st0 st0_val)
open Found.Pnp259 (xD cE_val eqv0 pc_bound run_len codeL_SE lt16 sel_out)
open Found.Pnp279 (finG sumG dgG)
open Found.Pnp281 (LX Xp xp_pad lead_pad)
open Found.Pnp278 (padE)

/-- D decides L at the input x within T |x| steps. -/
def DecAt (D : List Ins) (T : Nat -> Nat) (L : List Bool -> Bool) (x : List Bool) : Prop :=
  Exists fun N => Exists fun y => N <= T x.length /\ Runs D N 0 (inpR x) D.length y /\
    Inside D N (Cfg.mk 0 (inpR x)) /\ outBit (y 16) = L x

theorem len_app_ge (l : List Bool) : forall a : List Bool, l.length <= (a ++ l).length
  | [] => Nat.le_refl _
  | _ :: a => Nat.le_trans (len_app_ge l a) (Nat.le_succ _)

theorem xD_len (D : List Ins) (pad : List Bool) : pad.length <= (xD D pad).length :=
  Nat.le_trans (len_app_ge pad (encP D)) (len_app_ge (encP D ++ pad) _)

theorem diag_valA (K : List Bool -> Nat) (X : List Bool -> List Bool) (D : List Ins) (T : Nat -> Nat)
    (L : List Bool -> Bool) (w pad : List Bool) (hD : DecAt D T L (xD D pad)) (hX : X w = xD D pad)
    (hK : T (xD D pad).length <= K w) : outBit (dgG K X w) = !(L (xD D pad)) := by
  let x := xD D pad
  have ⟨N, y, hN, hr, hin, hout⟩ := hD
  let m := mD x
  let s0 : St := (0, rs0 x m)
  let t := K w
  have hNt : N <= t := Nat.le_trans hN hK
  have hc : cE x = encP D := cE_val D pad
  have hm : m = (encP D).length + 3 := by show (cE x).length + 3 = _; rw [hc]
  have hl : (encP D).length < s0.2.length := by
    show (encP D).length < (rs0 x m).length
    rw [len_rs0, hm, len17]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 16)) _
  have hpc : forall j, j < t -> (runD D j s0).1 <= D.length := fun j _ =>
    Nat.le_trans (Nat.le_of_eq (eqv0 D x m j).1.symm) (pc_bound D x N y hr hin j)
  have hfin : finG K X w = SE (runD D t s0).1 D (runD D t s0).2 := by
    show runL (enc (tr (K w)) (st0 (X w))) = _
    rw [hX, runL_val, st0_val, hc]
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
  have hhb : lead (tk 2 (codeL (finG K X w))) = 2 := by
    rw [hfin, codeL_SE _ D _ (Nat.le_of_eq hpcT), hpcT, (nth_end D).2]
    rfl
  have hr1 : tk 1 (readF (enc (tr 16) (rE (finG K X w)))) = tk 1 (y 16) := by
    have hv := se_vals (runD D t s0).1 D (runD D t s0).2 (Nat.le_of_eq hpcT)
    rw [hfin, hv.2.2.1, read_val 16 _ hlen, h16]
  have hs : sumG K X w = 2 + lead (tk 1 (y 16)) := by
    show lead (tk 2 (codeL (finG K X w))) + lead (tk 1 (readF (enc (tr 16) (rE (finG K X w))))) = _
    rw [hhb, hr1]
  rw [<- hout]
  exact sel_out (sumG K X w) (y 16) hs

/-- For every n0, no register program decides LX within 2^|x| steps on all inputs of length at
    least n0. -/
theorem lx_out_large (D : List Ins) (n0 : Nat)
    (hD : forall x, n0 <= x.length -> DecAt D pow2 LX x) : False := by
  let x := xD D (tr n0)
  have hx : n0 <= x.length := by
    have h := xD_len D (tr n0)
    rw [tr_len] at h
    exact h
  have hv := diag_valA lead Xp D pow2 LX (padE x) (tr n0) (hD x hx) (xp_pad x) (Nat.le_of_eq (lead_pad x).symm)
  exact Found.Pnp259.not_self (LX x) hv

end Found.Pnp282

#print axioms Found.Pnp282.len_app_ge
#print axioms Found.Pnp282.xD_len
#print axioms Found.Pnp282.diag_valA
#print axioms Found.Pnp282.lx_out_large
