/-
  T330 piece 1353. found/Pnp1353 -- equality of two bit registers (route (a)-2, step (viii), PNP_MAP
  note 91 progress 49: the node field of a readout or load record must equal the claimed last toucher
  in the claim table, both read as bit lists of the same width). eqB is the pure check and eqB_sound
  says it is equality. EqBAt q o a b Y Nn is four instructions: pop a bit of a, pop a bit of b and
  go on only when they agree, and at the end of a require b to be empty. eqb_run: it ends at Y when
  eqB holds and at Nn otherwise, within 2 |a| + 2 steps, with a and b empty when it accepts, keeping
  every other register).

  eqB, EqBAt; eqB_sound, eqB_refl, eqb_run.
    * eqB, EqBAt; eqB_sound, eqB_refl, eqb_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1330

namespace Found.Pnp1353

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp70 (bsel)

/-- Equality of bit lists. -/
def eqB : List Bool -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | false :: l, false :: m => eqB l m
  | false :: _, true :: _ => false
  | true :: _, false :: _ => false
  | true :: l, true :: m => eqB l m

theorem eqB_sound : forall (l m : List Bool), eqB l m = true -> l = m
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | false :: l, false :: m, h => congrArg (List.cons false) (eqB_sound l m h)
  | false :: _, true :: _, h => nomatch h
  | true :: _, false :: _, h => nomatch h
  | true :: l, true :: m, h => congrArg (List.cons true) (eqB_sound l m h)

theorem eqB_refl : forall l : List Bool, eqB l l = true
  | [] => rfl
  | false :: l => eqB_refl l
  | true :: l => eqB_refl l

structure EqBAt (q : List IIns) (o a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a (o + 3) (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop b Nn o Nn))
  i2 : inthI q (o + 2) = some (.base (.pop b Nn Nn o))
  i3 : inthI q (o + 3) = some (.base (.pop b Y Nn Nn))

/-- Comparing two bit registers. -/
theorem eqb_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : EqBAt q o a b Y Nn)
    (hab : Nat.beq a b = false) :
    forall (la lb : List Bool) (x : Nat -> List Bool), x a = la -> x b = lb ->
      Exists fun N => Exists fun y => N <= 2 * la.length + 2 /\ IRuns xs q N o x (bsel (eqB la lb) Y Nn) y /\
        (eqB la lb = true -> y a = [] /\ y b = []) /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> y i = x i
  | [], [], x, ha, hb => ⟨1 + 1, x, Nat.le_refl 2,
      iruns_seq xs q 1 1 _ _ _ _ _ _ (irun1_pop_nil xs q o a _ _ _ he.i0 x ha) (irun1_pop_nil xs q (o + 3) b _ _ _ he.i3 x hb),
      fun _ => ⟨ha, hb⟩, fun _ _ _ => rfl⟩
  | [], c :: m, x, ha, hb => by
    have s1 := irun1_pop_cons xs q (o + 3) b Y Nn Nn he.i3 x c m hb
    have s1' : IRuns xs q 1 (o + 3) x Nn (upd x b m) := by cases c <;> exact s1
    exact ⟨1 + 1, upd x b m, Nat.le_refl 2,
      iruns_seq xs q 1 1 _ _ _ _ _ _ (irun1_pop_nil xs q o a _ _ _ he.i0 x ha) s1',
      (fun h => nomatch h), fun i _ hi => upd_other x b i m hi⟩
  | false :: l, lb, x, ha, hb => by
    have s0 := irun1_pop_cons xs q o a (o + 3) (o + 1) (o + 2) he.i0 x false l ha
    let x1 := upd x a l
    have x1b : x1 b = lb := by show upd x a l b = lb; rw [upd_other x a b l (hcd' b a hab)]; exact hb
    have k1 : forall i, Nat.beq i a = false -> x1 i = x i := fun i hi => upd_other x a i l hi
    cases lb with
    | nil =>
      exact ⟨1 + 1, x1, Nat.add_le_add_right (Nat.le_add_left 1 _) 1,
        iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_nil xs q (o + 1) b _ _ _ he.i1 x1 x1b),
        (fun h => nomatch h), fun i h1 _ => k1 i h1⟩
    | cons c m =>
      have s1 := irun1_pop_cons xs q (o + 1) b Nn o Nn he.i1 x1 c m x1b
      let x2 := upd x1 b m
      have k2 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> x2 i = x i := fun i h1 h2 => by
        show upd x1 b m i = x i; rw [upd_other x1 b i m h2]; exact k1 i h1
      cases c with
      | true =>
        exact ⟨1 + 1, x2, Nat.add_le_add_right (Nat.le_add_left 1 _) 1, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
          (fun h => nomatch h), k2⟩
      | false =>
        have x2a : x2 a = l := by
          show upd x1 b m a = l; rw [upd_other x1 b a m hab]; exact upd_same x a l
        have x2b : x2 b = m := upd_same x1 b m
        obtain ⟨N, y, bN, R, ok, yk⟩ := eqb_run xs q o a b Y Nn he hab l m x2 x2a x2b
        refine ⟨1 + (1 + N), y, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 N _ _ _ _ _ _ s1 R), ok,
          fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩
        have e : 2 * (l.length + 1) + 2 = 1 + (1 + (2 * l.length + 2)) := by lib_nat
        show 1 + (1 + N) <= 2 * (l.length + 1) + 2
        rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left bN 1) 1
  | true :: l, lb, x, ha, hb => by
    have s0 := irun1_pop_cons xs q o a (o + 3) (o + 1) (o + 2) he.i0 x true l ha
    let x1 := upd x a l
    have x1b : x1 b = lb := by show upd x a l b = lb; rw [upd_other x a b l (hcd' b a hab)]; exact hb
    have k1 : forall i, Nat.beq i a = false -> x1 i = x i := fun i hi => upd_other x a i l hi
    cases lb with
    | nil =>
      exact ⟨1 + 1, x1, Nat.add_le_add_right (Nat.le_add_left 1 _) 1,
        iruns_seq xs q 1 1 _ _ _ _ _ _ s0 (irun1_pop_nil xs q (o + 2) b _ _ _ he.i2 x1 x1b),
        (fun h => nomatch h), fun i h1 _ => k1 i h1⟩
    | cons c m =>
      have s1 := irun1_pop_cons xs q (o + 2) b Nn Nn o he.i2 x1 c m x1b
      let x2 := upd x1 b m
      have k2 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> x2 i = x i := fun i h1 h2 => by
        show upd x1 b m i = x i; rw [upd_other x1 b i m h2]; exact k1 i h1
      cases c with
      | false =>
        exact ⟨1 + 1, x2, Nat.add_le_add_right (Nat.le_add_left 1 _) 1, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
          (fun h => nomatch h), k2⟩
      | true =>
        have x2a : x2 a = l := by
          show upd x1 b m a = l; rw [upd_other x1 b a m hab]; exact upd_same x a l
        have x2b : x2 b = m := upd_same x1 b m
        obtain ⟨N, y, bN, R, ok, yk⟩ := eqb_run xs q o a b Y Nn he hab l m x2 x2a x2b
        refine ⟨1 + (1 + N), y, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q 1 N _ _ _ _ _ _ s1 R), ok,
          fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩
        have e : 2 * (l.length + 1) + 2 = 1 + (1 + (2 * l.length + 2)) := by lib_nat
        show 1 + (1 + N) <= 2 * (l.length + 1) + 2
        rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left bN 1) 1

end Found.Pnp1353

#print axioms Found.Pnp1353.eqB_sound
#print axioms Found.Pnp1353.eqB_refl
#print axioms Found.Pnp1353.eqb_run
