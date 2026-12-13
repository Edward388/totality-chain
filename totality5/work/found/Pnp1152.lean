/-
  T330 piece 1152. found/Pnp1152 -- the acceptance test with a potential bound (route (a)-2,
  PNP_MAP note 91 (c): Pnp811 cnt_record and Pnp1076 acc_specFB with the count-ones loop of
  Pnp1151; when the position register starts with 6 ones (i) <= L, the acceptance test is a
  StageSpecB with bound aBP w L = 12 w + 1 + L + w, in place of aB w L = w (6 (L + w) + 6) + 1 + w
  with L a bound on the length of i).

  aBP; cntP: the bound and the arithmetic. cnt_recordP, acc_specP.
    * aBP, cntP, cnt_recordP, acc_specP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1076
import found.Pnp1151

namespace Found.Pnp1152

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp808 (ltB_true ltB_self)
open Found.Pnp810 (CntAt trs)
open Found.Pnp811 (strAt_log_pc)
open Found.Pnp958 (CmpAt)
open Found.Pnp960 (AccChkAt)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1076 (cmp_eqFB cmp_neB)
open Found.Pnp819 (ones)

def aBP (w L : Nat) : Nat := w * 12 + 1 + L + w

theorem cntP (N1 o1 o0 p w L : Nat) (b1 : N1 + o1 <= p * 12 + 1 + o0) (hp : p < w) (hL : o0 <= L) :
    N1 <= w * 12 + 1 + L :=
  Nat.le_trans (Nat.le_add_right N1 o1) (Nat.le_trans b1 (Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_right 12 (Nat.le_of_lt hp)) 1) hL))

theorem cnt_recordP (xs : List (List Bool)) (q : List IIns) (o k i c t z : Nat) (h : CntAt q o k i c t z)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (ht : x t = [])
    :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (lg s).pc * 12 + 1 + 6 * ones (x i) /\ IRuns xs q N o x z y /\
      binV (y i) = s * (w + 2) + (lg s).pc /\ y c = trs (lg s).pc ++ x c /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r := by
  have hb : forall e, e < (lg s).pc -> strAt xs k (s * (w + 2) + 0 + e) = some true := fun e he => by
    rw [Nat.add_zero, strAt_log_pc xs k w lg T s e hk hs (Nat.lt_trans he hpc), ltB_true e _ he]
  have hf : strAt xs k (s * (w + 2) + 0 + (lg s).pc) = some false := by
    rw [Nat.add_zero, strAt_log_pc xs k w lg T s _ hk hs hpc, ltB_self]
  have := Found.Pnp1151.cnt_runP xs q o k i c t z h hic htc hit (s * (w + 2)) (lg s).pc 0 x hx ht hb hf
  rw [Nat.add_zero] at this
  exact this

theorem acc_specP (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x0 : Nat -> List Bool) (L : Nat) :
    StageSpecB xs q o Acc Bad
      (fun x => binV (x i) = s * (w + 2) /\ x t = [] /\ x c = [] /\ 6 * ones (x i) <= L /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> x r = x0 r)
      (fun y => y c = [] /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x0 r)
      ((lg s).pc = H) (aBP w L) := by
  refine ⟨fun x hx hH => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, _, y1c, y1t, k1⟩ := cnt_recordP xs q o k i c t (o + 10) h.cn hic htc hit w lg T s hk hs hpc
      x hx.1 hx.2.1
    rw [hx.2.2.1, Found.Pnp785.app_nil'] at y1c
    have y1c' : y1 c = trs H := by rw [y1c, hH]
    obtain ⟨y2, R2, y2c, k2⟩ := cmp_eqFB xs q c Acc Bad H (o + 10) y1 h.cm y1c'
    refine ⟨N1 + (H + 1), y2, ?_, iruns_seq xs q N1 _ o (o + 10) Acc x y1 y2 R1 R2, y2c, ?_, fun r ri rc rt => ?_⟩
    · exact Nat.add_le_add (cntP N1 _ _ _ w L b1 hpc hx.2.2.2.1) (by rw [← hH]; exact hpc)
    · rw [k2 t htc]; exact y1t
    · rw [k2 r rc, k1 r ri rc rt]; exact hx.2.2.2.2 r ri rc rt
  · obtain ⟨N1, y1, b1, R1, _, y1c, _, _⟩ := cnt_recordP xs q o k i c t (o + 10) h.cn hic htc hit w lg T s hk hs hpc
      x hx.1 hx.2.1
    rw [hx.2.2.1, Found.Pnp785.app_nil'] at y1c
    obtain ⟨N2, y2, b2, R2⟩ := cmp_neB xs q c Acc Bad H (o + 10) (lg s).pc y1 h.cm y1c hn
    exact ⟨N1 + N2, y2, Nat.add_le_add (cntP N1 _ _ _ w L b1 hpc hx.2.2.2.1) (Nat.le_trans b2 hpc),
      iruns_seq xs q N1 N2 o (o + 10) Bad x y1 y2 R1 R2⟩

end Found.Pnp1152

#print axioms Found.Pnp1152.cntP
#print axioms Found.Pnp1152.cnt_recordP
#print axioms Found.Pnp1152.acc_specP
