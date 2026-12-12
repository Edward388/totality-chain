/-
  stmt/clay/BoxTri — T45C-b5a: a square sum split into diagonals, without subtraction.
  For F : Nat → Nat → Q, with row sums R F a n = sum_{b ≤ n} F a b and the triangle recursion
      tr2 F 0 j = R F 0 j,   tr2 F (i+1) j = R F (i+1) j + tr2 F i (j+1)      (= sum_{a ≤ i} R F a (i + j − a))
  we have tr2 F i (j+1) = tr2 F i j + cv2 F i (j+1) (tr2_succ), tr2 F i 0 = sum_{k ≤ i} cv2 F k 0 (tr2_diag), and when
  the rows are constant past N, tr2 F i (N + m) = sum_{a ≤ i} R F a N (tr2_box).  Hence for F truncated at N in b
  (trunc) the box sum is the diagonals k ≤ N plus the corners cv2 F N (u+1), u < N (box_split).  Peeling the top of a
  diagonal (peel) and its vanishing past N (cv2_trunc_zero) give
      cv2 (trunc F) N' (u+1) + cv2 F u (N'+1) = cv2 F N' (u+1)   for N' = u + m + 1 (corner).
  Lean 4 core only, no axioms.
-/
import stmt.clay.Cv2
import stmt.clay.SmoothSU2

namespace Open.YangMillsC.BoxTri

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Cv2 Open.YangMillsC.SmoothSU2 Open.YangMillsC.AltFact LibRing

/-- row sums: sum_{b ≤ n} F a b -/
def R (F : Nat → Nat → Q) (a n : Nat) : Q := qsumR (F a) (n + 1)

def tr2 (F : Nat → Nat → Q) : Nat → Nat → Q
  | 0, j => R F 0 j
  | i + 1, j => ratR.add (R F (i + 1) j) (tr2 F i (j + 1))

theorem tr2_succ (F : Nat → Nat → Q) : ∀ i j, tr2 F i (j + 1) = ratR.add (tr2 F i j) (cv2 F i (j + 1))
  | 0, j => rfl
  | i + 1, j => by
    show ratR.add (ratR.add (R F (i + 1) j) (F (i + 1) (j + 1))) (tr2 F i (j + 1 + 1)) =
      ratR.add (ratR.add (R F (i + 1) j) (tr2 F i (j + 1))) (ratR.add (F (i + 1) (j + 1)) (cv2 F i (j + 1 + 1)))
    rw [tr2_succ F i (j + 1)]; lib_ring

theorem tr2_diag (F : Nat → Nat → Q) : ∀ i, tr2 F i 0 = qsumR (fun k => cv2 F k 0) (i + 1)
  | 0 => rfl
  | i + 1 => by
    show ratR.add (ratR.add ratR.zero (F (i + 1) 0)) (tr2 F i (0 + 1)) =
      ratR.add (qsumR (fun k => cv2 F k 0) (i + 1)) (ratR.add (F (i + 1) 0) (cv2 F i (0 + 1)))
    rw [tr2_succ F i 0, tr2_diag F i]; lib_ring

theorem tr2_box (F : Nat → Nat → Q) (N : Nat) (h : ∀ a m, R F a (N + m) = R F a N) :
    ∀ i m, tr2 F i (N + m) = qsumR (fun a => R F a N) (i + 1)
  | 0, m => by show R F 0 (N + m) = ratR.add ratR.zero (R F 0 N); rw [h 0 m]; lib_ring
  | i + 1, m => by
    show ratR.add (R F (i + 1) (N + m)) (tr2 F i (N + (m + 1))) =
      ratR.add (qsumR (fun a => R F a N) (i + 1)) (R F (i + 1) N)
    rw [h (i + 1) m, tr2_box F N h i (m + 1)]; lib_ring

theorem tr2_shift (F : Nat → Nat → Q) (i j : Nat) : ∀ m,
    tr2 F i (j + m) = ratR.add (tr2 F i j) (qsumR (fun u => cv2 F i (j + (u + 1))) m)
  | 0 => by show tr2 F i j = ratR.add (tr2 F i j) ratR.zero; lib_ring
  | m + 1 => by
    show tr2 F i (j + m + 1) = ratR.add (tr2 F i j) (ratR.add (qsumR (fun u => cv2 F i (j + (u + 1))) m)
      (cv2 F i (j + m + 1)))
    rw [tr2_succ F i (j + m), tr2_shift F i j m]; lib_ring

/-! ## truncation in the second index -/

def trunc (F : Nat → Nat → Q) (N : Nat) (a b : Nat) : Q := cond (Nat.ble b N) (F a b) ratR.zero

theorem ble_trans : ∀ a b c : Nat, Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h, _ => Bool.noConfusion h
  | _ + 1, _ + 1, 0, _, h => Bool.noConfusion h
  | a + 1, b + 1, c + 1, h1, h2 => ble_trans a b c h1 h2

theorem ble_false : ∀ n m : Nat, Nat.ble (n + m + 1) n = false
  | 0, m => rfl
  | n + 1, m => by
    show Nat.ble (n + 1 + m) n = false
    rw [add_rc n m]; exact ble_false n m

theorem sum_trunc_const (f : Nat → Q) (N : Nat) : ∀ m,
    qsumR (fun b => cond (Nat.ble b N) (f b) ratR.zero) (N + 1 + m) =
      qsumR (fun b => cond (Nat.ble b N) (f b) ratR.zero) (N + 1)
  | 0 => rfl
  | m + 1 => by
    show ratR.add (qsumR (fun b => cond (Nat.ble b N) (f b) ratR.zero) (N + 1 + m))
      (cond (Nat.ble (N + 1 + m) N) (f (N + 1 + m)) ratR.zero) = _
    rw [sum_trunc_const f N m, add_rc N m, ble_false N m]
    show ratR.add _ ratR.zero = _; lib_ring

theorem trunc_rows (F : Nat → Nat → Q) (N : Nat) : ∀ a m, R (trunc F N) a (N + m) = R (trunc F N) a N := by
  intro a m
  show qsumR (fun b => cond (Nat.ble b N) (F a b) ratR.zero) (N + m + 1) =
    qsumR (fun b => cond (Nat.ble b N) (F a b) ratR.zero) (N + 1)
  rw [← add_rc N m]
  exact sum_trunc_const (F a) N m

theorem sum_congr_le (f g : Nat → Q) (N : Nat) (h : ∀ b, Nat.ble b N = true → f b = g b) :
    ∀ n, Nat.ble n (N + 1) = true → qsumR f n = qsumR g n
  | 0, _ => rfl
  | n + 1, hn => by
    show ratR.add (qsumR f n) (f n) = ratR.add (qsumR g n) (g n)
    rw [sum_congr_le f g N h n (ble_succ n N hn), h n hn]

/-- the rows of the truncation agree with the rows of F up to N -/
theorem trunc_row (F : Nat → Nat → Q) (N a : Nat) : R (trunc F N) a N = R F a N :=
  sum_congr_le (trunc F N a) (F a) N (fun b hb => by show cond (Nat.ble b N) (F a b) ratR.zero = F a b; rw [hb]; rfl)
    (N + 1) (ble_refl N)

/-- **the box sum is the diagonals k ≤ N plus the corners** -/
theorem box_split (F : Nat → Nat → Q) (N : Nat) :
    qsumR (fun a => R F a N) (N + 1) =
      ratR.add (qsumR (fun k => cv2 (trunc F N) k 0) (N + 1)) (qsumR (fun u => cv2 (trunc F N) N (0 + (u + 1))) N) := by
  have e1 : qsumR (fun a => R F a N) (N + 1) = qsumR (fun a => R (trunc F N) a N) (N + 1) := by
    have g : ∀ n, qsumR (fun a => R F a N) n = qsumR (fun a => R (trunc F N) a N) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show ratR.add (qsumR (fun a => R F a N) n) (R F n N) = ratR.add (qsumR (fun a => R (trunc F N) a N) n)
          (R (trunc F N) n N)
        rw [ih, trunc_row]
    exact g _
  rw [e1, ← tr2_box (trunc F N) N (trunc_rows F N) N 0, ← tr2_diag]
  have e2 := tr2_shift (trunc F N) N 0 N
  rw [show (0 : Nat) + N = N from Nat.zero_add N] at e2
  exact e2

/-- the diagonals k ≤ N are not touched by the truncation -/
theorem diag_trunc (F : Nat → Nat → Q) (N k : Nat) (hk : Nat.ble k N = true) : cv2 (trunc F N) k 0 = cv2 F k 0 :=
  cv2_congr _ _ k 0 (fun a b hab => by
    have hb : Nat.ble b N = true := ble_trans b k N (by rw [← show a + b = k from hab]; exact ble_right b a) hk
    show cond (Nat.ble b N) (F a b) ratR.zero = F a b
    rw [hb]; rfl)

/-! ## corners -/

/-- the top part of a diagonal: Dp F s m j = sum_{t < m} F (s + m − t) (j + t) -/
def Dp (F : Nat → Nat → Q) (s : Nat) : Nat → Nat → Q
  | 0, _ => ratR.zero
  | m + 1, j => ratR.add (F (s + m + 1) j) (Dp F s m (j + 1))

theorem peel (F : Nat → Nat → Q) (s : Nat) : ∀ m j, cv2 F (s + m) j = ratR.add (Dp F s m j) (cv2 F s (j + m))
  | 0, j => by show cv2 F s j = ratR.add ratR.zero (cv2 F s j); lib_ring
  | m + 1, j => by
    show ratR.add (F (s + m + 1) j) (cv2 F (s + m) (j + 1)) =
      ratR.add (ratR.add (F (s + m + 1) j) (Dp F s m (j + 1))) (cv2 F s (j + (m + 1)))
    rw [peel F s m (j + 1), succ_add' j m]; lib_ring

theorem cv2_trunc_zero (F : Nat → Nat → Q) (N : Nat) : ∀ s m, cv2 (trunc F N) s (N + 1 + m) = ratR.zero
  | 0, m => by
    show cond (Nat.ble (N + 1 + m) N) (F 0 (N + 1 + m)) ratR.zero = ratR.zero
    rw [add_rc N m, ble_false N m]; rfl
  | s + 1, m => by
    show ratR.add (cond (Nat.ble (N + 1 + m) N) (F (s + 1) (N + 1 + m)) ratR.zero)
      (cv2 (trunc F N) s (N + 1 + (m + 1))) = ratR.zero
    rw [add_rc N m, ble_false N m, cv2_trunc_zero F N s (m + 1)]
    show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

theorem dp_trunc (F : Nat → Nat → Q) (N s : Nat) : ∀ m j, Nat.ble (j + m) (N + 1) = true →
    Dp (trunc F N) s m j = Dp F s m j
  | 0, _, _ => rfl
  | m + 1, j, h => by
    show ratR.add (cond (Nat.ble j N) (F (s + m + 1) j) ratR.zero) (Dp (trunc F N) s m (j + 1)) =
      ratR.add (F (s + m + 1) j) (Dp F s m (j + 1))
    have h' : Nat.ble (j + 1 + m) (N + 1) = true := by rw [succ_add' j m]; exact h
    have hj : Nat.ble j N = true := by
      have := ble_trans (j + 1) (j + 1 + m) (N + 1) (ble_left m (j + 1)) h'
      exact this
    rw [hj, dp_trunc F N s m (j + 1) h']
    rfl

/-- **a corner of the truncated box**: cv2 (trunc F N) N (u+1) = cv2 F N (u+1) − cv2 F u (N+1), N = u + m + 1 -/
theorem corner (F : Nat → Nat → Q) (u m : Nat) :
    ratR.add (cv2 (trunc F (u + m + 1)) (u + m + 1) (u + 1)) (cv2 F u (u + m + 1 + 1)) = cv2 F (u + m + 1) (u + 1) := by
  have p1 := peel (trunc F (u + m + 1)) u (m + 1) (u + 1)
  have p2 := peel F u (m + 1) (u + 1)
  have z := cv2_trunc_zero F (u + m + 1) u 0
  have hb : Nat.ble (u + 1 + (m + 1)) (u + m + 1 + 1) = true := by
    rw [succ_add' u (m + 1)]; exact ble_refl (u + m + 1 + 1)
  have d := dp_trunc F (u + m + 1) u (m + 1) (u + 1) hb
  have e : u + 1 + (m + 1) = u + m + 1 + 1 + 0 := (succ_add' u (m + 1)).trans rfl
  rw [e] at p1 p2
  show ratR.add (cv2 (trunc F (u + m + 1)) (u + (m + 1)) (u + 1)) (cv2 F u (u + m + 1 + 1)) = cv2 F (u + (m + 1)) (u + 1)
  rw [p1, p2, z, d]
  show ratR.add (ratR.add (Dp F u (m + 1) (u + 1)) ratR.zero) (cv2 F u (u + m + 1 + 1)) =
    ratR.add (Dp F u (m + 1) (u + 1)) (cv2 F u (u + m + 1 + 1))
  lib_ring

end Open.YangMillsC.BoxTri

#print axioms Open.YangMillsC.BoxTri.tr2_succ
#print axioms Open.YangMillsC.BoxTri.tr2_diag
#print axioms Open.YangMillsC.BoxTri.tr2_box
#print axioms Open.YangMillsC.BoxTri.tr2_shift
#print axioms Open.YangMillsC.BoxTri.ble_trans
#print axioms Open.YangMillsC.BoxTri.ble_false
#print axioms Open.YangMillsC.BoxTri.sum_trunc_const
#print axioms Open.YangMillsC.BoxTri.trunc_rows
#print axioms Open.YangMillsC.BoxTri.sum_congr_le
#print axioms Open.YangMillsC.BoxTri.trunc_row
#print axioms Open.YangMillsC.BoxTri.box_split
#print axioms Open.YangMillsC.BoxTri.diag_trunc
#print axioms Open.YangMillsC.BoxTri.peel
#print axioms Open.YangMillsC.BoxTri.cv2_trunc_zero
#print axioms Open.YangMillsC.BoxTri.dp_trunc
#print axioms Open.YangMillsC.BoxTri.corner
