/-
  T330 piece 1170. found/Pnp1170 -- the per-step costs qK and cOk of the universal check are
  bounded by fixed monotone formulas in the program width and the code length (route (a)-2,
  PNP_MAP note 91 progress 8, step (s1): qK P w = qKn w n and cOk P w = cOkn (costP P) w with
  n = |P| + costP P; both formulas are monotone, and by Pnp1169 n <= 42 |encP P s| and
  costP P <= 41 |encP P s|, so qK P w <= qKn w (42 |encP P s|) and cOk P w <= cOkn (41 |encP P s|) w;
  the formulas are kept unevaluated so that no large-coefficient identity is needed).

  kBKn, qKn, cOkn: the formulas. mono7, kBK_mono, qKn_mono, cOkn_mono: monotone. n_le, qK_le,
  cOk_le: the bounds.
    * kBK_mono, qKn_mono, cOkn_mono, n_le, qK_le, cOk_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1169
import found.Pnp1148
import found.Pnp1072

namespace Found.Pnp1170

open Found.Pnp774 (IIns)
open Found.Pnp822 (encP)
open Found.Pnp847 (costP)
open Found.Pnp1072 (qK jK bBK kBK)
open Found.Pnp1148 (cOk)

def qKn (w n : Nat) : Nat :=
  26 * w + 15 * w + 31 + ((7 * (7 * (7 * n + n + 3) + 30) + kBK n) + bBK n) + 2

def cOkn (c w : Nat) : Nat := 3 * (c + 11 * w + 21) + 7 * w + 4

theorem kBK_mono (n m : Nat) (h : n <= m) : kBK n <= kBK m :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h 9)
    (Nat.mul_le_mul_left 7 (Nat.add_le_add (Nat.add_le_add_right h 1) h))) (Nat.mul_le_mul_left 7 h)) 6

theorem bBK_mono (n m : Nat) (h : n <= m) : bBK n <= bBK m :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 7 h) h) 34)
    (kBK_mono n m h)) (Nat.mul_le_mul_left 5 (Nat.add_le_add_right h 1))) (Nat.add_le_add_right h 1)

theorem qKn_mono (w n m : Nat) (h : n <= m) : qKn w n <= qKn w m :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 7 (Nat.add_le_add_right (Nat.mul_le_mul_left 7
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 7 h) h) 3)) 30)) (kBK_mono n m h))
    (bBK_mono n m h)) _) 2

theorem cOkn_mono (w c d : Nat) (h : c <= d) : cOkn c w <= cOkn d w :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (Nat.add_le_add_right (Nat.add_le_add_right h _) 21)) _) 4

theorem e42 (L : Nat) : 42 * L = L + 41 * L := by lib_nat

theorem n_le (P : List IIns) (s : List Bool) : P.length + costP P <= 42 * (encP P s).length := by
  rw [e42 (encP P s).length]
  exact Nat.add_le_add (Found.Pnp1169.len_le s P) (Found.Pnp1169.costP_le s P)

theorem qK_le (P : List IIns) (w : Nat) (s : List Bool) : qK P w <= qKn w (42 * (encP P s).length) :=
  qKn_mono w _ _ (n_le P s)

theorem cOk_le (P : List IIns) (w : Nat) (s : List Bool) : cOk P w <= cOkn (41 * (encP P s).length) w :=
  cOkn_mono w _ _ (Found.Pnp1169.costP_le s P)

end Found.Pnp1170

#print axioms Found.Pnp1170.kBK_mono
#print axioms Found.Pnp1170.bBK_mono
#print axioms Found.Pnp1170.qKn_mono
#print axioms Found.Pnp1170.cOkn_mono
#print axioms Found.Pnp1170.e42
#print axioms Found.Pnp1170.n_le
#print axioms Found.Pnp1170.qK_le
#print axioms Found.Pnp1170.cOk_le
