/-
  T330 piece 779. found/Pnp779 -- adding one to a binary register (route (a)-2, step (ix-1): the
  index arithmetic of indexed programs; a plain register-machine fragment).

  A register holds a number in binary, least significant bit on top (Pnp774.binV). INC r t adds
  one, using the register t (empty before and after) to count the carries. The layout (offsets
  from o):
    0: pop r (empty -> 3, 0 -> 3, 1 -> 1)   1: push t true   2: jmp 0
    3: push r true   4: pop t (empty -> 7, else -> 5)   5: push r false   6: jmp 4   (end at 7).
  inc_run: from o with r = l and t = [], INC ends at o + 7 within 6 (lead l) + 3 steps, r holds
  incL l, t is empty and every other register is unchanged; binV (incL l) = binV l + 1 (binV_inc).
  The cost is the number of carries, so n increments from 0 cost O(n) in all.
    * onesL, zsL, lead, hi, incL; binV_inc, inc_eq; IncAt, incAt_of_frag, Keep, keep_trans, inc_up, inc_down, ar6, inc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp70
import found.Pnp774
import found.Pnp98

namespace Found.Pnp779

open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons bsel nsym)
open Found.Pnp774 (binV)

def onesL : Nat -> List Bool
  | 0 => []
  | k + 1 => true :: onesL k

def zsL : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: zsL k

/-- The number of leading ones. -/
def lead : List Bool -> Nat
  | [] => 0
  | false :: _ => 0
  | true :: t => lead t + 1

/-- What is left after the leading ones and the first zero. -/
def hi : List Bool -> List Bool
  | [] => []
  | false :: t => t
  | true :: t => hi t

def incL : List Bool -> List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incL t

theorem binV_inc : forall l : List Bool, binV (incL l) = binV l + 1
  | [] => rfl
  | false :: _ => rfl
  | true :: t => by
    show 2 * binV (incL t) = 2 * binV t + 1 + 1
    rw [binV_inc t, Nat.mul_succ]

theorem inc_eq : forall l : List Bool, incL l = zsL (lead l) ++ (true :: hi l)
  | [] => rfl
  | false :: _ => rfl
  | true :: t => congrArg (List.cons false) (inc_eq t)

def incP (r t : Nat) : List Ins :=
  [.pop r 3 3 1, .push t true, .jmp 0, .push r true, .pop t 7 5 5, .push r false, .jmp 4]

structure IncAt (prog : List Ins) (o r t : Nat) : Prop where
  i0 : nthI prog o = some (.pop r (o + 3) (o + 3) (o + 1))
  i1 : nthI prog (o + 1) = some (.push t true)
  i2 : nthI prog (o + 2) = some (.jmp o)
  i3 : nthI prog (o + 3) = some (.push r true)
  i4 : nthI prog (o + 4) = some (.pop t (o + 7) (o + 5) (o + 5))
  i5 : nthI prog (o + 5) = some (.push r false)
  i6 : nthI prog (o + 6) = some (.jmp (o + 4))

theorem incAt_of_frag (prog : List Ins) (o r t : Nat) (hf : Frag prog o (incP r t)) : IncAt prog o r t :=
  IncAt.mk (hf 0 _ rfl) (hf 1 _ rfl) (hf 2 _ rfl) (hf 3 _ rfl) (hf 4 _ rfl) (hf 5 _ rfl) (hf 6 _ rfl)

/-- Registers other than r and t are kept. -/
def Keep (r t : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i

theorem keep_trans (r t : Nat) (x y z : Nat -> List Bool) (h1 : Keep r t x y) (h2 : Keep r t y z) : Keep r t x z :=
  fun i a b => (h2 i a b).trans (h1 i a b)

theorem keep_upd_r (r t : Nat) (x : Nat -> List Bool) (v : List Bool) : Keep r t x (upd x r v) :=
  fun i a _ => upd_other x r i v a

theorem keep_upd_t (r t : Nat) (x : Nat -> List Bool) (v : List Bool) : Keep r t x (upd x t v) :=
  fun i _ b => upd_other x t i v b

/-- The upward phase: carries move from r to t. -/
theorem inc_up (prog : List Ins) (o r t : Nat) (he : IncAt prog o r t) (hrt : Nat.beq r t = false) :
    forall (l : List Bool) (k : Nat) (x : Nat -> List Bool), x r = l -> x t = onesL k ->
      Exists fun N => Exists fun y => N <= 3 * lead l + 2 /\ Runs prog N o x (o + 4) y /\
        y r = true :: hi l /\ y t = onesL (k + lead l) /\ Keep r t x y
  | [], k, x, hr, ht => by
    have s0 := run1_pop_nil prog o r (o + 3) (o + 3) (o + 1) he.i0 x hr
    have s1 := run1_push prog (o + 3) r true he.i3 x
    refine ⟨2, _, Nat.le_refl 2, runs_seq prog 1 1 o (o + 3) (o + 4) x x _ s0 s1, ?_, ?_, keep_upd_r r t x _⟩
    · rw [upd_same, hr]; rfl
    · rw [upd_other x r t _ (nsym r t hrt), ht]; rfl
  | false :: l, k, x, hr, ht => by
    have s0 := run1_pop_cons prog o r (o + 3) (o + 3) (o + 1) he.i0 x false l hr
    have s1 := run1_push prog (o + 3) r true he.i3 (upd x r l)
    refine ⟨2, _, Nat.le_refl 2, runs_seq prog 1 1 o (o + 3) (o + 4) x _ _ s0 s1, ?_, ?_,
      keep_trans r t _ _ _ (keep_upd_r r t x l) (keep_upd_r r t _ _)⟩
    · rw [upd_same, upd_same]; rfl
    · rw [upd_other _ r t _ (nsym r t hrt), upd_other x r t _ (nsym r t hrt), ht]; rfl
  | true :: l, k, x, hr, ht => by
    have s0 := run1_pop_cons prog o r (o + 3) (o + 3) (o + 1) he.i0 x true l hr
    have s1 := run1_push prog (o + 1) t true he.i1 (upd x r l)
    have s2 := run1_jmp prog (o + 2) o he.i2 (upd (upd x r l) t (true :: upd x r l t))
    have hr1 : upd (upd x r l) t (true :: upd x r l t) r = l := by
      rw [upd_other _ t r _ hrt, upd_same]
    have ht1 : upd (upd x r l) t (true :: upd x r l t) t = onesL (k + 1) := by
      rw [upd_same, upd_other x r t _ (nsym r t hrt), ht]; rfl
    obtain ⟨N, y, hN, hR, hy1, hy2, hk⟩ := inc_up prog o r t he hrt l (k + 1) _ hr1 ht1
    refine ⟨3 + N, y, ?_, runs_seq prog 3 N o o (o + 4) x _ y
      (runs_seq prog 2 1 o (o + 2) o x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2) hR,
      hy1, ?_, keep_trans r t _ _ _ (keep_trans r t _ _ _ (keep_upd_r r t x l) (keep_upd_t r t _ _)) hk⟩
    · show 3 + N <= 3 * (lead l + 1) + 2
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (3 * lead l + 2) 3]
      exact Nat.add_le_add_left hN 3
    · rw [hy2]
      show onesL (k + 1 + lead l) = onesL (k + (lead l + 1))
      rw [Nat.add_right_comm, Nat.add_assoc]

/-- The downward phase: each counted carry becomes a zero on r. -/
theorem inc_down (prog : List Ins) (o r t : Nat) (he : IncAt prog o r t) (hrt : Nat.beq r t = false) :
    forall (m : Nat) (s : List Bool) (x : Nat -> List Bool), x t = onesL m -> x r = s ->
      Exists fun N => Exists fun y => N <= 3 * m + 1 /\ Runs prog N (o + 4) x (o + 7) y /\
        y r = zsL m ++ s /\ y t = [] /\ Keep r t x y
  | 0, s, x, ht, hr =>
    ⟨1, x, Nat.le_refl 1, run1_pop_nil prog (o + 4) t (o + 7) (o + 5) (o + 5) he.i4 x ht, hr, ht,
      fun _ _ _ => rfl⟩
  | m + 1, s, x, ht, hr => by
    have s0 := run1_pop_cons prog (o + 4) t (o + 7) (o + 5) (o + 5) he.i4 x true (onesL m) ht
    have s1 := run1_push prog (o + 5) r false he.i5 (upd x t (onesL m))
    have s2 := run1_jmp prog (o + 6) (o + 4) he.i6 (upd (upd x t (onesL m)) r (false :: upd x t (onesL m) r))
    have ht1 : upd (upd x t (onesL m)) r (false :: upd x t (onesL m) r) t = onesL m := by
      rw [upd_other _ r t _ (nsym r t hrt), upd_same]
    have hr1 : upd (upd x t (onesL m)) r (false :: upd x t (onesL m) r) r = false :: s := by
      rw [upd_same, upd_other x t r _ hrt, hr]
    obtain ⟨N, y, hN, hR, hy1, hy2, hk⟩ := inc_down prog o r t he hrt m (false :: s) _ ht1 hr1
    refine ⟨3 + N, y, ?_, runs_seq prog 3 N (o + 4) (o + 4) (o + 7) x _ y
      (runs_seq prog 2 1 (o + 4) (o + 6) (o + 4) x _ _
        (runs_seq prog 1 1 (o + 4) (o + 5) (o + 6) x _ _ s0 s1) s2) hR, ?_, hy2,
      keep_trans r t _ _ _ (keep_trans r t _ _ _ (keep_upd_t r t x _) (keep_upd_r r t _ _)) hk⟩
    · show 3 + N <= 3 * (m + 1) + 1
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (3 * m + 1) 3]
      exact Nat.add_le_add_left hN 3
    · rw [hy1]
      exact zs_app m s
where
  zs_app : forall (m : Nat) (s : List Bool), zsL m ++ false :: s = zsL (m + 1) ++ s
    | 0, _ => rfl
    | m + 1, s => congrArg (List.cons false) (zs_app m s)

theorem ar6 (u : Nat) : u + u + 3 = (u + 2) + (u + 1) := by
  rw [Nat.add_assoc u 2, Nat.add_comm 2 (u + 1)]
  rfl

/-- INC adds one to r within 6 (lead l) + 3 steps. -/
theorem inc_run (prog : List Ins) (o r t : Nat) (he : IncAt prog o r t) (hrt : Nat.beq r t = false)
    (l : List Bool) (x : Nat -> List Bool) (hr : x r = l) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 6 * lead l + 3 /\ Runs prog N o x (o + 7) y /\
      y r = incL l /\ y t = [] /\ Keep r t x y := by
  obtain ⟨N1, y1, h1, R1, a1, b1, k1⟩ := inc_up prog o r t he hrt l 0 x hr ht
  rw [Nat.zero_add] at b1
  obtain ⟨N2, y2, h2, R2, a2, b2, k2⟩ := inc_down prog o r t he hrt (lead l) _ y1 b1 a1
  refine ⟨N1 + N2, y2, ?_, runs_seq prog N1 N2 o (o + 4) (o + 7) x y1 y2 R1 R2, ?_, b2,
    keep_trans r t _ _ _ k1 k2⟩
  · have e : 6 * lead l + 3 = (3 * lead l + 2) + (3 * lead l + 1) := by
      rw [show 6 = 3 + 3 from rfl, Found.Pnp98.add_mul']
      exact ar6 (3 * lead l)
    rw [e]
    exact Nat.add_le_add h1 h2
  · rw [a2, inc_eq]

end Found.Pnp779

#print axioms Found.Pnp779.binV_inc
#print axioms Found.Pnp779.inc_eq
#print axioms Found.Pnp779.incAt_of_frag
#print axioms Found.Pnp779.keep_trans
#print axioms Found.Pnp779.inc_up
#print axioms Found.Pnp779.inc_down
#print axioms Found.Pnp779.ar6
#print axioms Found.Pnp779.inc_run
#print axioms Found.Pnp779.keep_upd_r
#print axioms Found.Pnp779.keep_upd_t
