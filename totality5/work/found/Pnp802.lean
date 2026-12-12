/-
  T330 piece 802. found/Pnp802 -- adding one to a binary register inside an indexed program (route
  (a)-2, route R1: Pnp779's INC with the one-step facts of Pnp801, so indexed programs keep binary
  position counters).

  IIncAt q o r t: the seven instructions of INC sit in q at o as plain instructions. Then iinc_run:
  from o with r = l and t = [], the indexed run ends at o + 7 within 6 (lead l) + 3 steps, r holds
  incL l, t is empty, and the other registers are kept; the proofs are those of Pnp779 step by step.
    * IIncAt; iinc_up, iinc_down, iinc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp801
import found.Pnp779

namespace Found.Pnp802

open Found.Pnp20 (Ins Cfg upd upd_same upd_other)
open Found.Pnp70 (bsel nsym)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL zsL lead hi incL inc_eq Keep keep_trans keep_upd_r keep_upd_t)

structure IIncAt (q : List IIns) (o r t : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop r (o + 3) (o + 3) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.push t true))
  i2 : inthI q (o + 2) = some (.base (.jmp o))
  i3 : inthI q (o + 3) = some (.base (.push r true))
  i4 : inthI q (o + 4) = some (.base (.pop t (o + 7) (o + 5) (o + 5)))
  i5 : inthI q (o + 5) = some (.base (.push r false))
  i6 : inthI q (o + 6) = some (.base (.jmp (o + 4)))

/-- The upward phase: carries move from r to t. -/
theorem iinc_up (xs : List (List Bool)) (q : List IIns) (o r t : Nat) (he : IIncAt q o r t) (hrt : Nat.beq r t = false) :
    forall (l : List Bool) (k : Nat) (x : Nat -> List Bool), x r = l -> x t = onesL k ->
      Exists fun N => Exists fun y => N <= 3 * lead l + 2 /\ IRuns xs q N o x (o + 4) y /\
        y r = true :: hi l /\ y t = onesL (k + lead l) /\ Keep r t x y
  | [], k, x, hr, ht => by
    have s0 := irun1_pop_nil xs q o r (o + 3) (o + 3) (o + 1) he.i0 x hr
    have s1 := irun1_push xs q (o + 3) r true he.i3 x
    refine ⟨2, _, Nat.le_refl 2, iruns_seq xs q 1 1 o (o + 3) (o + 4) x x _ s0 s1, ?_, ?_, keep_upd_r r t x _⟩
    · rw [upd_same, hr]; rfl
    · rw [upd_other x r t _ (nsym r t hrt), ht]; rfl
  | false :: l, k, x, hr, ht => by
    have s0 := irun1_pop_cons xs q o r (o + 3) (o + 3) (o + 1) he.i0 x false l hr
    have s1 := irun1_push xs q (o + 3) r true he.i3 (upd x r l)
    refine ⟨2, _, Nat.le_refl 2, iruns_seq xs q 1 1 o (o + 3) (o + 4) x _ _ s0 s1, ?_, ?_,
      keep_trans r t _ _ _ (keep_upd_r r t x l) (keep_upd_r r t _ _)⟩
    · rw [upd_same, upd_same]; rfl
    · rw [upd_other _ r t _ (nsym r t hrt), upd_other x r t _ (nsym r t hrt), ht]; rfl
  | true :: l, k, x, hr, ht => by
    have s0 := irun1_pop_cons xs q o r (o + 3) (o + 3) (o + 1) he.i0 x true l hr
    have s1 := irun1_push xs q (o + 1) t true he.i1 (upd x r l)
    have s2 := irun1_jmp xs q (o + 2) o he.i2 (upd (upd x r l) t (true :: upd x r l t))
    have hr1 : upd (upd x r l) t (true :: upd x r l t) r = l := by
      rw [upd_other _ t r _ hrt, upd_same]
    have ht1 : upd (upd x r l) t (true :: upd x r l t) t = onesL (k + 1) := by
      rw [upd_same, upd_other x r t _ (nsym r t hrt), ht]; rfl
    obtain ⟨N, y, hN, hR, hy1, hy2, hk⟩ := iinc_up xs q o r t he hrt l (k + 1) _ hr1 ht1
    refine ⟨3 + N, y, ?_, iruns_seq xs q 3 N o o (o + 4) x _ y
      (iruns_seq xs q 2 1 o (o + 2) o x _ _ (iruns_seq xs q 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2) hR,
      hy1, ?_, keep_trans r t _ _ _ (keep_trans r t _ _ _ (keep_upd_r r t x l) (keep_upd_t r t _ _)) hk⟩
    · show 3 + N <= 3 * (lead l + 1) + 2
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (3 * lead l + 2) 3]
      exact Nat.add_le_add_left hN 3
    · rw [hy2]
      show onesL (k + 1 + lead l) = onesL (k + (lead l + 1))
      rw [Nat.add_right_comm, Nat.add_assoc]

/-- The downward phase: each counted carry becomes a zero on r. -/
theorem iinc_down (xs : List (List Bool)) (q : List IIns) (o r t : Nat) (he : IIncAt q o r t) (hrt : Nat.beq r t = false) :
    forall (m : Nat) (s : List Bool) (x : Nat -> List Bool), x t = onesL m -> x r = s ->
      Exists fun N => Exists fun y => N <= 3 * m + 1 /\ IRuns xs q N (o + 4) x (o + 7) y /\
        y r = zsL m ++ s /\ y t = [] /\ Keep r t x y
  | 0, s, x, ht, hr =>
    ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q (o + 4) t (o + 7) (o + 5) (o + 5) he.i4 x ht, hr, ht,
      fun _ _ _ => rfl⟩
  | m + 1, s, x, ht, hr => by
    have s0 := irun1_pop_cons xs q (o + 4) t (o + 7) (o + 5) (o + 5) he.i4 x true (onesL m) ht
    have s1 := irun1_push xs q (o + 5) r false he.i5 (upd x t (onesL m))
    have s2 := irun1_jmp xs q (o + 6) (o + 4) he.i6 (upd (upd x t (onesL m)) r (false :: upd x t (onesL m) r))
    have ht1 : upd (upd x t (onesL m)) r (false :: upd x t (onesL m) r) t = onesL m := by
      rw [upd_other _ r t _ (nsym r t hrt), upd_same]
    have hr1 : upd (upd x t (onesL m)) r (false :: upd x t (onesL m) r) r = false :: s := by
      rw [upd_same, upd_other x t r _ hrt, hr]
    obtain ⟨N, y, hN, hR, hy1, hy2, hk⟩ := iinc_down xs q o r t he hrt m (false :: s) _ ht1 hr1
    refine ⟨3 + N, y, ?_, iruns_seq xs q 3 N (o + 4) (o + 4) (o + 7) x _ y
      (iruns_seq xs q 2 1 (o + 4) (o + 6) (o + 4) x _ _
        (iruns_seq xs q 1 1 (o + 4) (o + 5) (o + 6) x _ _ s0 s1) s2) hR, ?_, hy2,
      keep_trans r t _ _ _ (keep_trans r t _ _ _ (keep_upd_t r t x _) (keep_upd_r r t _ _)) hk⟩
    · show 3 + N <= 3 * (m + 1) + 1
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (3 * m + 1) 3]
      exact Nat.add_le_add_left hN 3
    · rw [hy1]
      exact Found.Pnp779.inc_down.zs_app m s

/-- INC adds one to r within 6 (lead l) + 3 steps. -/
theorem iinc_run (xs : List (List Bool)) (q : List IIns) (o r t : Nat) (he : IIncAt q o r t) (hrt : Nat.beq r t = false)
    (l : List Bool) (x : Nat -> List Bool) (hr : x r = l) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 6 * lead l + 3 /\ IRuns xs q N o x (o + 7) y /\
      y r = incL l /\ y t = [] /\ Keep r t x y := by
  obtain ⟨N1, y1, h1, R1, a1, b1, k1⟩ := iinc_up xs q o r t he hrt l 0 x hr ht
  rw [Nat.zero_add] at b1
  obtain ⟨N2, y2, h2, R2, a2, b2, k2⟩ := iinc_down xs q o r t he hrt (lead l) _ y1 b1 a1
  refine ⟨N1 + N2, y2, ?_, iruns_seq xs q N1 N2 o (o + 4) (o + 7) x y1 y2 R1 R2, ?_, b2,
    keep_trans r t _ _ _ k1 k2⟩
  · have e : 6 * lead l + 3 = (3 * lead l + 2) + (3 * lead l + 1) := by
      rw [show 6 = 3 + 3 from rfl, Found.Pnp98.add_mul']
      exact Found.Pnp779.ar6 (3 * lead l)
    rw [e]
    exact Nat.add_le_add h1 h2
  · rw [a2, inc_eq]

end Found.Pnp802

#print axioms Found.Pnp802.iinc_up
#print axioms Found.Pnp802.iinc_down
#print axioms Found.Pnp802.iinc_run
