/-
  T330 piece 1060. found/Pnp1060 -- the program position after a fetch is short (route (a)-2, route
  R1, the time count (viii): the fetch of Pnp862 first empties the position register, so after it
  the register has at most as many bits as the fetch took steps (Pnp1016.iruns_len), at most
  7 |p1| + costP p1 + 3; the kind dispatch of Pnp859 adds at most 30 + 6 ones steps, so after the
  fetch and dispatch of Pnp876 the position has at most 7 (7 |p1| + costP p1 + 3) + 30 bits; the
  loop of the pc check needs this to bound the emptying cost of the next round).

  ones_le_len: ones l <= |l|. len_step: the length after a run of N steps from a short register.
  rfetch_runL, ft_runL: Pnp862 and Pnp876 with the length bound.
    * ones_le_len, len_step, rfetch_runL, ft_runL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp876
import found.Pnp1016

namespace Found.Pnp1060

open Found.Pnp774 (IIns binV)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp844 (hdrB)
open Found.Pnp847 (codeL costP)
open Found.Pnp852 (Regs fetch_run)
open Found.Pnp861 (clr_run)
open Found.Pnp862 (RFetchAt)
open Found.Pnp859 (tagX tag_run)
open Found.Pnp876 (FTAt encP_app)

theorem ones_le_len : forall l : List Bool, ones l <= l.length
  | [] => Nat.le_refl 0
  | false :: l => Nat.le_trans (ones_le_len l) (Nat.le_succ _)
  | true :: l => Nat.succ_le_succ (ones_le_len l)

theorem len_step (L1 L2 N2 o y L : Nat) (hl : L2 <= L1 + N2) (hb : N2 + 6 * y <= 30 + 6 * o) (h1 : L1 <= L)
    (ho : o <= L1) : L2 <= 7 * L + 30 := by
  have hN : N2 <= 30 + 6 * o := Nat.le_trans (Nat.le_add_right N2 _) hb
  have ho' : o <= L := Nat.le_trans ho h1
  refine Nat.le_trans hl (Nat.le_trans (Nat.add_le_add h1 (Nat.le_trans hN (Nat.add_le_add_left (Nat.mul_le_mul_left 6 ho') 30))) ?_)
  have e : L + (30 + 6 * L) = 7 * L + 30 := by lib_nat
  rw [e]
  exact Nat.le_refl _

theorem rfetch_runL (xs : List (List Bool)) (q : List IIns) (o k i c t a cnt tm E X A B Pp Pq Pj Pr : Nat)
    (h : RFetchAt q o k i c t a cnt tm E X A B Pp Pq Pj Pr) (R : Regs i c t a cnt tm)
    (p1 p2 : List IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ p2) s))
    (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (x i).length + 7 * p1.length + costP p1 + 4 /\
      (y i).length <= 7 * p1.length + costP p1 + 3 /\
      IRuns xs q N o x E y /\ binV (y i) = codeL p1 /\ y a = trs p1.length /\ y cnt = [] /\ y tm = [] /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r a = false ->
        Nat.beq r cnt = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y1, R1, i1, k1⟩ := clr_run xs q o i (o + 1) h.cl (x i) x rfl
  have hk' : nthS xs k = some ([] ++ encP (p1 ++ p2) s) := hk
  obtain ⟨N2, y, b2, R2, i2, a2, n2, m2, t2, k2⟩ := fetch_run xs q (o + 1) k i c t a cnt tm E X A B Pp Pq Pj Pr h.fe R p1 p2 s []
    hk' y1 (by rw [i1]; rfl) (by rw [k1 t (beq_symm i t R.it)]; exact ht)
    (by rw [k1 a R.ai]; exact ha) (by rw [k1 cnt R.ni]; exact hn) (by rw [k1 tm R.mi]; exact hm)
  have o1 : ones (y1 i) = 0 := by rw [i1]; rfl
  have yl : (y i).length <= 7 * p1.length + costP p1 + 3 := by
    refine Nat.le_trans (Found.Pnp1016.iruns_len xs q _ _ _ _ _ R2 i) ?_
    rw [i1]
    show 0 + N2 <= _
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_right N2 _) (by rw [o1, Nat.mul_zero, Nat.add_zero] at b2; exact b2)
  refine ⟨(x i).length + 1 + N2, y, ?_, yl, iruns_seq xs q _ _ o (o + 1) E x y1 y R1 R2, by rw [i2]; exact Nat.zero_add _,
    by rw [a2], n2, m2, t2, ?_⟩
  · rw [o1, Nat.mul_zero, Nat.add_zero] at b2
    have e : (x i).length + 1 + N2 + 6 * ones (y i) = (x i).length + 1 + (N2 + 6 * ones (y i)) := by lib_nat
    have e2 : (x i).length + 7 * p1.length + costP p1 + 4 = (x i).length + 1 + (7 * p1.length + costP p1 + 3) := by lib_nat
    rw [e, e2]
    exact Nat.add_le_add_left b2 _
  · intro r ri rc rt ra rn rm
    rw [k2 r ri rc rt ra rn rm]
    exact k1 r ri

theorem ft_runL (xs : List (List Bool)) (q : List IIns)
    (o k i c t a cnt tm E X A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (h : FTAt q o k i c t a cnt tm E X A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT) (R : Regs i c t a cnt tm)
    (p1 p2 : List IIns) (ins : IIns) (s : List Bool) (hk : nthS xs k = some (encP (p1 ++ ins :: p2) s))
    (x : Nat -> List Bool) (ht : x t = []) (ha : x a = trs p1.length) (hn : x cnt = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= (x i).length + 7 * p1.length + costP p1 + 34 /\
      (y i).length <= 7 * (7 * p1.length + costP p1 + 3) + 30 /\
      IRuns xs q N o x (tagX Pp' Pj' Pr' PdF PdT ins) y /\ binV (y i) = codeL p1 + (hdrB ins).length /\
      y a = trs p1.length /\ y cnt = [] /\ y tm = [] /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> Nat.beq r a = false ->
        Nat.beq r cnt = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, b1, l1, R1, i1, a1, n1, m1, t1, k1⟩ :=
    rfetch_runL xs q o k i c t a cnt tm E X A B Pp Pq Pj Pr h.fe R p1 (ins :: p2) s hk x ht ha hn hm
  obtain ⟨cd, hc, hl⟩ := encP_app (ins :: p2) s p1
  rw [hc] at hk
  obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := tag_run xs q E k i t A' B' Pd' Pp' Pj' Pr' PdF PdT h.tg R.it ins p2 s cd hk y1
    (by rw [i1, hl]) t1
  have yl : (y i).length <= 7 * (7 * p1.length + costP p1 + 3) + 30 :=
    len_step _ _ _ _ _ _ (Found.Pnp1016.iruns_len xs q _ _ _ _ _ R2 i) b2 l1 (ones_le_len _)
  refine ⟨N1 + N2, y, ?_, yl, iruns_seq xs q _ _ o E _ x y1 y R1 R2, by rw [i2, hl], ?_, ?_, ?_, t2, ?_⟩
  · have s' := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
    have e2 : (x i).length + 7 * p1.length + costP p1 + 4 + (30 + 6 * ones (y1 i)) =
        (x i).length + 7 * p1.length + costP p1 + 34 + 6 * ones (y1 i) := by lib_nat
    rw [e1, e2] at s'
    exact Found.Pnp834.le_cancel_r _ _ _ s'
  · rw [k2 a R.ai R.aT]; exact a1
  · rw [k2 cnt R.ni R.nt]; exact n1
  · rw [k2 tm R.mi R.mt]; exact m1
  · intro r ri rc rt ra rn rm
    rw [k2 r ri rt]
    exact k1 r ri rc rt ra rn rm

end Found.Pnp1060

#print axioms Found.Pnp1060.ones_le_len
#print axioms Found.Pnp1060.len_step
#print axioms Found.Pnp1060.rfetch_runL
#print axioms Found.Pnp1060.ft_runL
