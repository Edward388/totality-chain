/-
  T330 piece 1375. found/Pnp1375 -- the arithmetic of the count fields (route (a)-2, step (viii),
  PNP_MAP note 91 progress 66): with lo = L + P hi (P = 2^s, L the low bits) and guessed gaps, the
  checks L + F1 + G = P (the first part of the window ends inside segment hi with gap G), G = 0 when
  F3 > 0 (a second part starts exactly at the segment end), F3 + G3 = P and F1 + F3 = len give the
  window hypotheses h1, h2, h3 and hn of win_claim (cnt_h1, cnt_h2, cnt_h3), and the readout count
  F1' = L gives hlo of out_F2 (cnt_hlo); all through the segment index of seg_low (Pnp1373)).

  cnt_h1, cnt_h2, cnt_h3, cnt_hlo.
    * cnt_h1, cnt_h2, cnt_h3, cnt_hlo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1374

namespace Found.Pnp1375

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)

theorem cnt_h1 (low hi : List Bool) (F1 G : Nat) (h : binV low + F1 + G = pw 2 low.length) :
    binV low + pw 2 low.length * binV hi + F1 <=
      (segI (pw 2 low.length) (binV low + pw 2 low.length * binV hi) + 1) * pw 2 low.length := by
  rw [Found.Pnp1373.seg_low]
  have e1 : binV low + pw 2 low.length * binV hi + F1 = pw 2 low.length * binV hi + (binV low + F1) := by lib_nat
  have e2 : (binV hi + 1) * pw 2 low.length = pw 2 low.length * binV hi + pw 2 low.length := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ G) (Nat.le_of_eq h)) _

theorem cnt_h2 (low hi : List Bool) (F1 F3 G : Nat) (h : binV low + F1 + G = pw 2 low.length)
    (hg : 0 < F3 -> G = 0) :
    0 < F3 -> binV low + pw 2 low.length * binV hi + F1 =
      (segI (pw 2 low.length) (binV low + pw 2 low.length * binV hi) + 1) * pw 2 low.length := fun h3 => by
  rw [Found.Pnp1373.seg_low]
  rw [hg h3, Nat.add_zero] at h
  have e1 : binV low + pw 2 low.length * binV hi + F1 = pw 2 low.length * binV hi + (binV low + F1) := by lib_nat
  have e2 : (binV hi + 1) * pw 2 low.length = pw 2 low.length * binV hi + pw 2 low.length := by lib_nat
  rw [e1, e2, h]

theorem cnt_h3 (P F3 G3 : Nat) (h : F3 + G3 = P) : F3 <= P := Nat.le_trans (Nat.le_add_right F3 G3) (Nat.le_of_eq h)

theorem cnt_hlo (low hi : List Bool) (F1 : Nat) (h : F1 = binV low) :
    segI (pw 2 low.length) (binV low + pw 2 low.length * binV hi) * pw 2 low.length + F1 =
      binV low + pw 2 low.length * binV hi := by
  rw [Found.Pnp1373.seg_low, h, Nat.mul_comm, Nat.add_comm]

end Found.Pnp1375

#print axioms Found.Pnp1375.cnt_h1
#print axioms Found.Pnp1375.cnt_h2
#print axioms Found.Pnp1375.cnt_h3
#print axioms Found.Pnp1375.cnt_hlo
