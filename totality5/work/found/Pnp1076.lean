/-
  T330 piece 1076. found/Pnp1076 -- the acceptance test within a step bound (route (a)-2, route
  R1, the time count (viii): the count of Pnp811 takes at most pc (6 B + 6) + 1 steps with
  B = |x i| + pc, and the compare loop of Pnp958 at most n + 1 steps on a counter of n ones; with
  pc < w and |x i| <= L the acceptance test of Pnp990 is a StageSpecB with bound
  w (6 (L + w) + 6) + 1 + w).

  cmp_eqFB, cmp_neB: the compare loop with its step count. aB: the bound. acc_specFB: acc_specF
  as a StageSpecB, with |x i| <= L in the precondition.
    * cmp_eqFB, cmp_neB, aB, cnt_le, acc_specFB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp990
import found.Pnp1011

namespace Found.Pnp1076

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp811 (cnt_record)
open Found.Pnp958 (CmpAt cmp_shift)
open Found.Pnp960 (AccChkAt)
open Found.Pnp1011 (StageSpecB)

theorem cmp_eqFB (xs : List (List Bool)) (q : List IIns) (R Acc Bad : Nat) : forall (H o : Nat) (x : Nat -> List Bool),
    CmpAt q o R H Acc Bad -> x R = trs H -> Exists fun y => IRuns xs q (H + 1) o x Acc y /\ y R = [] /\
      forall r, Nat.beq r R = false -> y r = x r
  | 0, o, x, h, hx => ⟨x, irun1_pop_nil xs q o R Acc Bad Bad h.fin x hx, hx, fun _ _ => rfl⟩
  | H + 1, o, x, h, hx => by
    have r1 := irun1_pop_cons xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x true (trs H) hx
    obtain ⟨y, R2, yR, yk⟩ := cmp_eqFB xs q R Acc Bad H (o + 1) (upd x R (trs H)) (cmp_shift q o R H Acc Bad h)
      (upd_same x R _)
    have e : 1 + (H + 1) = H + 1 + 1 := Nat.add_comm 1 (H + 1)
    have R3 := iruns_seq xs q 1 (H + 1) o (o + 0 + 1) Acc x _ y r1 R2
    rw [e] at R3
    exact ⟨y, R3, yR, fun r hr => (yk r hr).trans (upd_other x R r _ hr)⟩

theorem cmp_neB (xs : List (List Bool)) (q : List IIns) (R Acc Bad : Nat) : forall (H o n : Nat) (x : Nat -> List Bool),
    CmpAt q o R H Acc Bad -> x R = trs n -> (n = H -> False) ->
      Exists fun N => Exists fun y => N <= n + 1 /\ IRuns xs q N o x Bad y
  | 0, o, 0, _, _, _, hne => absurd rfl hne
  | 0, o, n + 1, x, h, hx, _ => ⟨1, _, Nat.succ_le_succ (Nat.zero_le _), irun1_pop_cons xs q o R Acc Bad Bad h.fin x true (trs n) hx⟩
  | H + 1, o, 0, x, h, hx, _ => ⟨1, x, Nat.le_refl 1,
      irun1_pop_nil xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x hx⟩
  | H + 1, o, n + 1, x, h, hx, hne => by
    have r1 := irun1_pop_cons xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x true (trs n) hx
    obtain ⟨N, y, bN, R2⟩ := cmp_neB xs q R Acc Bad H (o + 1) n (upd x R (trs n)) (cmp_shift q o R H Acc Bad h)
      (upd_same x R _) (fun e => hne (congrArg Nat.succ e))
    exact ⟨1 + N, y, by rw [Nat.add_comm 1 N]; exact Nat.succ_le_succ bN,
      iruns_seq xs q 1 N o (o + 0 + 1) Bad x _ y r1 R2⟩

def aB (w L : Nat) : Nat := w * (6 * (L + w) + 6) + 1 + w

theorem cnt_le (p w l L : Nat) (hp : p < w) (hl : l <= L) : p * (6 * (l + p) + 6) + 1 <= w * (6 * (L + w) + 6) + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_of_lt hp)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add hl (Nat.le_of_lt hp))) 6)) 1

theorem acc_specFB (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x0 : Nat -> List Bool) (L : Nat) :
    StageSpecB xs q o Acc Bad
      (fun x => binV (x i) = s * (w + 2) /\ x t = [] /\ x c = [] /\ (x i).length <= L /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> x r = x0 r)
      (fun y => y c = [] /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x0 r)
      ((lg s).pc = H) (aB w L) := by
  refine ⟨fun x hx hH => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, _, y1c, y1t, k1⟩ := cnt_record xs q o k i c t (o + 10) h.cn hic htc hit w lg T s hk hs hpc
      ((x i).length + (lg s).pc) x hx.1 hx.2.1 (Nat.le_refl _)
    rw [hx.2.2.1, Found.Pnp785.app_nil'] at y1c
    have y1c' : y1 c = trs H := by rw [y1c, hH]
    obtain ⟨y2, R2, y2c, k2⟩ := cmp_eqFB xs q c Acc Bad H (o + 10) y1 h.cm y1c'
    refine ⟨N1 + (H + 1), y2, ?_, iruns_seq xs q N1 _ o (o + 10) Acc x y1 y2 R1 R2, y2c, ?_, fun r ri rc rt => ?_⟩
    · exact Nat.add_le_add (Nat.le_trans b1 (cnt_le _ _ _ _ hpc hx.2.2.2.1)) (by rw [← hH]; exact hpc)
    · rw [k2 t htc]; exact y1t
    · rw [k2 r rc, k1 r ri rc rt]; exact hx.2.2.2.2 r ri rc rt
  · obtain ⟨N1, y1, b1, R1, _, y1c, _, _⟩ := cnt_record xs q o k i c t (o + 10) h.cn hic htc hit w lg T s hk hs hpc
      ((x i).length + (lg s).pc) x hx.1 hx.2.1 (Nat.le_refl _)
    rw [hx.2.2.1, Found.Pnp785.app_nil'] at y1c
    obtain ⟨N2, y2, b2, R2⟩ := cmp_neB xs q c Acc Bad H (o + 10) (lg s).pc y1 h.cm y1c hn
    exact ⟨N1 + N2, y2, Nat.add_le_add (Nat.le_trans b1 (cnt_le _ _ _ _ hpc hx.2.2.2.1)) (Nat.le_trans b2 hpc),
      iruns_seq xs q N1 N2 o (o + 10) Bad x y1 y2 R1 R2⟩

end Found.Pnp1076

#print axioms Found.Pnp1076.cmp_eqFB
#print axioms Found.Pnp1076.cmp_neB
#print axioms Found.Pnp1076.cnt_le
#print axioms Found.Pnp1076.acc_specFB
