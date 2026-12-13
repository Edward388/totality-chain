/-
  T330 piece 1321. found/Pnp1321 -- window cells at linear offsets (route (a)-2, step (viii),
  PNP_MAP note 91 progress 44, part (c4): the source of segment s + d of a window (Pnp1320) is a block
  that touched it, so its bottom lies below the end of that segment and the start srcK of its cell
  list is at most (s + d) b (srcK_le). For a window with bottom lo in segment s, the cell lo + e of the
  same segment is cell (lo - srcK 0) + e of the source list (cell0), and the cell (s + 1) b + e of the
  next segment is cell ((s + 1) b - srcK 1) + e of its source list (cell1). So both parts of the
  window are a skip followed by a decode, as Pnp1319 dec2_mkL needs).

  ble_ff', touch_lt, seg_le, srcK_le, sub_add', cell0, cell1.
    * srcK_le, cell0, cell1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1320
import found.Pnp1316

namespace Found.Pnp1321

open Found.Pnp20 (Cfg)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp731 (nthC)
open Found.Pnp740 (nthP touchH)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp743 (Val rdC)
open Found.Pnp1320 (srcV srcL srcK rdC_src0 rdC_src1)

theorem ble_ff' : forall (a b : Nat), Nat.ble a b = false -> b < a
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_ff' a b h)

/-- A block touching segment t has its bottom below the end of t. -/
theorem touch_lt (b : Nat) (H : Nat -> List (Prod Nat Nat)) (r t m : Nat) (h : touchH b H r t m = true) :
    (nthP (H m) r).1 < t * b + b := by
  have h' : (!(Nat.ble (t * b + b) (nthP (H m) r).1)) = true := h
  cases hb : Nat.ble (t * b + b) (nthP (H m) r).1 with
  | false => exact ble_ff' _ _ hb
  | true => rw [hb] at h'; exact nomatch h'

/-- A position below the end of segment t has segment at most t. -/
theorem seg_le (b : Nat) (hb : 1 <= b) (i t : Nat) (h : i < t * b + b) : segI b i <= t := by
  have sp := segI_spec b hb i
  cases Found.Pnp1315.tri (segI b i) t with
  | inl l => exact Nat.le_of_lt l
  | inr h2 =>
    cases h2 with
    | inl e => rw [e]; exact Nat.le_refl t
    | inr g =>
      have m1 : (t + 1) * b <= segI b i * b := Nat.mul_le_mul_right b g
      have e : (t + 1) * b = t * b + b := Nat.succ_mul t b
      rw [e] at m1
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans m1 sp.1) h) (Nat.lt_irrefl _)

/-- The start of the source list of segment s + d is at most (s + d) b. -/
theorem srcK_le (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (w r d : Nat) :
    srcK b H w r d <= (segI b (nthP (H w) r).1 + d) * b := by
  unfold srcK srcV
  cases hl : lastB (touchH b H r (segI b (nthP (H w) r).1 + d)) w with
  | none => exact Nat.zero_le _
  | some w' =>
    show segI b (nthP (H w') r).1 * b <= _
    have t := (lastB_some _ w w' hl).2
    exact Nat.mul_le_mul_right b (seg_le b hb _ _ (touch_lt b H r _ w' t))

theorem sub_add' (lo e K : Nat) (h : K <= lo) : lo + e - K = lo - K + e := by
  obtain ⟨d, hd⟩ := Found.Pnp732.le_ex2 K lo h
  rw [hd, Nat.add_assoc, Found.Pnp1316.add_sub_l, Found.Pnp1316.add_sub_l]

/-- A cell of the window in the segment of its bottom. -/
theorem cell0 (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r e : Nat)
    (hc : c.regs r = []) (hs : segI b ((nthP (H w) r).1 + e) = segI b (nthP (H w) r).1) :
    rdC c b H vals w r ((nthP (H w) r).1 + e) =
      nthC (srcL b H vals w r 0) ((nthP (H w) r).1 - srcK b H w r 0 + e) := by
  rw [rdC_src0 c b H vals w r _ hc hs, sub_add']
  exact Nat.le_trans (srcK_le b hb H w r 0) (segI_spec b hb _).1

/-- A cell of the window in the next segment. -/
theorem cell1 (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r e : Nat)
    (hc : c.regs r = []) (he : e < b) :
    rdC c b H vals w r ((segI b (nthP (H w) r).1 + 1) * b + e) =
      nthC (srcL b H vals w r 1) ((segI b (nthP (H w) r).1 + 1) * b - srcK b H w r 1 + e) := by
  have hs : Not (segI b ((segI b (nthP (H w) r).1 + 1) * b + e) = segI b (nthP (H w) r).1) := by
    rw [Found.Pnp713.segI_eq b hb _ (segI b (nthP (H w) r).1 + 1) (Nat.le_add_right _ e) (Nat.add_lt_add_left he _)]
    exact fun h => absurd h (Nat.succ_ne_self _)
  rw [rdC_src1 c b H vals w r _ hc hs, sub_add']
  exact srcK_le b hb H w r 1

end Found.Pnp1321

#print axioms Found.Pnp1321.ble_ff'
#print axioms Found.Pnp1321.touch_lt
#print axioms Found.Pnp1321.seg_le
#print axioms Found.Pnp1321.srcK_le
#print axioms Found.Pnp1321.sub_add'
#print axioms Found.Pnp1321.cell0
#print axioms Found.Pnp1321.cell1
