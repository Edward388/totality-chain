/-
  T330 piece 1371. found/Pnp1371 -- checking that one binary register is the other plus one (route
  (a)-2, step (viii), PNP_MAP note 91 progress 64 design, part (iii)): numbers are bit lists with the
  least significant bit first (Pnp774.binV), so b = a + 1 at the same width means: some ones of a
  meet zeros of b (the carry), then a zero of a meets a one of b, and the rest is equal. incB is this
  check; incB_sound gives binV m = binV l + 1 and equal lengths. IncAt q o a b Y Nn is three
  instructions followed by EqBAt (Pnp1353). inc_run: it ends at Y when incB holds and at Nn
  otherwise, within 2 |a| + 2 steps, with a and b empty when it accepts, keeping every other register).

  incB, IncAt; incB_sound, two_le, two_le0, inc_run.
    * incB, IncAt; incB_sound, inc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1353

namespace Found.Pnp1371

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp70 (bsel)
open Found.Pnp1353 (eqB eqB_sound eqB_refl EqBAt eqb_run)

/-- The second list is the first plus one at the same width (least significant bit first). -/
def incB : List Bool -> List Bool -> Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => false
  | true :: l, false :: m => incB l m
  | true :: _, true :: _ => false
  | false :: l, true :: m => eqB l m
  | false :: _, false :: _ => false

theorem incB_sound : forall (l m : List Bool), incB l m = true -> binV m = binV l + 1 /\ m.length = l.length
  | [], [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | true :: l, false :: m, h => by
    obtain ⟨h1, h2⟩ := incB_sound l m h
    refine ⟨?_, congrArg Nat.succ h2⟩
    show 2 * binV m = 2 * binV l + 1 + 1
    rw [h1]; lib_nat
  | true :: _, true :: _, h => nomatch h
  | false :: l, true :: m, h => by
    have e := eqB_sound l m h
    rw [e]; exact ⟨rfl, rfl⟩
  | false :: _, false :: _, h => nomatch h

structure IncAt (q : List IIns) (o a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a Nn (o + 2) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop b Nn o Nn))
  i2 : inthI q (o + 2) = some (.base (.pop b Nn Nn (o + 3)))
  eq : EqBAt q (o + 3) a b Y Nn

theorem two_le (n : Nat) (N : Nat) (h : N <= 2 * n + 2) : 1 + (1 + N) <= 2 * (n + 1) + 2 := by
  have e : 2 * (n + 1) + 2 = 1 + (1 + (2 * n + 2)) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left h 1) 1

theorem two_le0 (n : Nat) : 1 + 1 <= 2 * (n + 1) + 2 := Nat.add_le_add_right (Nat.le_add_left 1 _) 1

/-- Checking b = a + 1. -/
theorem inc_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : IncAt q o a b Y Nn)
    (hab : Nat.beq a b = false) :
    forall (la lb : List Bool) (x : Nat -> List Bool), x a = la -> x b = lb ->
      Exists fun N => Exists fun y => N <= 2 * la.length + 2 /\ IRuns xs q N o x (bsel (incB la lb) Y Nn) y /\
        (incB la lb = true -> y a = [] /\ y b = []) /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> y i = x i
  | [], lb, x, ha, _ => by
    have r0 : IRuns xs q 1 o x Nn x := irun1_pop_nil xs q o a _ _ _ he.i0 x ha
    cases lb with
    | nil => exact ⟨1, x, Nat.le_succ_of_le (Nat.le_refl 1), r0, (fun h => nomatch h), fun _ _ _ => rfl⟩
    | cons c m => exact ⟨1, x, Nat.le_succ_of_le (Nat.le_refl 1), r0, (fun h => nomatch h), fun _ _ _ => rfl⟩
  | c :: l, lb, x, ha, hb => by
    let x1 := upd x a l
    have x1b : x1 b = lb := by show upd x a l b = lb; rw [upd_other x a b l (hcd' b a hab)]; exact hb
    have k1 : forall i, Nat.beq i a = false -> x1 i = x i := fun i hi => upd_other x a i l hi
    cases c with
    | true =>
      have s0 : IRuns xs q 1 o x (o + 1) x1 := irun1_pop_cons xs q o a Nn (o + 2) (o + 1) he.i0 x true l ha
      cases lb with
      | nil =>
        exact ⟨1 + 1, x1, two_le0 l.length,
          iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_nil xs q (o + 1) b _ _ _ he.i1 x1 x1b),
          (fun h => nomatch h), fun i h1 _ => k1 i h1⟩
      | cons d m =>
        let x2 := upd x1 b m
        have k2 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> x2 i = x i := fun i h1 h2 => by
          show upd x1 b m i = x i; rw [upd_other x1 b i m h2]; exact k1 i h1
        cases d with
        | true =>
          have s1 : IRuns xs q 1 (o + 1) x1 Nn x2 := irun1_pop_cons xs q (o + 1) b Nn o Nn he.i1 x1 true m x1b
          exact ⟨1 + 1, x2, two_le0 l.length, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1, (fun h => nomatch h), k2⟩
        | false =>
          have s1 : IRuns xs q 1 (o + 1) x1 o x2 := irun1_pop_cons xs q (o + 1) b Nn o Nn he.i1 x1 false m x1b
          have x2a : x2 a = l := by
            show upd x1 b m a = l; rw [upd_other x1 b a m hab]; exact upd_same x a l
          have x2b : x2 b = m := upd_same x1 b m
          obtain ⟨N, y, bN, R, ok, yk⟩ := inc_run xs q o a b Y Nn he hab l m x2 x2a x2b
          exact ⟨1 + (1 + N), y, two_le l.length N bN,
            iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 N _ _ _ _ _ _ s1 R), ok,
            fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩
    | false =>
      have s0 : IRuns xs q 1 o x (o + 2) x1 := irun1_pop_cons xs q o a Nn (o + 2) (o + 1) he.i0 x false l ha
      cases lb with
      | nil =>
        exact ⟨1 + 1, x1, two_le0 l.length,
          iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_nil xs q (o + 2) b _ _ _ he.i2 x1 x1b),
          (fun h => nomatch h), fun i h1 _ => k1 i h1⟩
      | cons d m =>
        let x2 := upd x1 b m
        have k2 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> x2 i = x i := fun i h1 h2 => by
          show upd x1 b m i = x i; rw [upd_other x1 b i m h2]; exact k1 i h1
        cases d with
        | false =>
          have s1 : IRuns xs q 1 (o + 2) x1 Nn x2 := irun1_pop_cons xs q (o + 2) b Nn Nn (o + 3) he.i2 x1 false m x1b
          exact ⟨1 + 1, x2, two_le0 l.length, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1, (fun h => nomatch h), k2⟩
        | true =>
          have s1 : IRuns xs q 1 (o + 2) x1 (o + 3) x2 := irun1_pop_cons xs q (o + 2) b Nn Nn (o + 3) he.i2 x1 true m x1b
          have x2a : x2 a = l := by
            show upd x1 b m a = l; rw [upd_other x1 b a m hab]; exact upd_same x a l
          have x2b : x2 b = m := upd_same x1 b m
          obtain ⟨N, y, bN, R, ok, yk⟩ := eqb_run xs q (o + 3) a b Y Nn he.eq hab l m x2 x2a x2b
          exact ⟨1 + (1 + N), y, two_le l.length N bN,
            iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 N _ _ _ _ _ _ s1 R), ok,
            fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩

end Found.Pnp1371

#print axioms Found.Pnp1371.incB_sound
#print axioms Found.Pnp1371.two_le
#print axioms Found.Pnp1371.two_le0
#print axioms Found.Pnp1371.inc_run
