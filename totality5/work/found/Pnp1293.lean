/-
  T330 piece 1293. found/Pnp1293 -- comparing two bit lists (route (a)-2, step (viii), part (b2):
  the checker compares a field it has read with an expected value, for example a block number or a
  claimed last-touch, bit by bit. The gadget CmpAt q o a b yes no is four pops: pop a, then pop b
  against the bit just read; a mismatch or a length difference goes to no, both empty goes to yes.
  cmp_run: from lists la, lb in a, b it ends at bsel (beqL la lb) yes no within 2 |la| + 2 steps,
  keeping every register but a and b; beqL_eq and beqL_self tie beqL to equality).

  beqL, CmpAt; beqL_eq, beqL_self, e_st, le22, cmp_run.
    * beqL, CmpAt; beqL_eq, cmp_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1292

namespace Found.Pnp1293

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp70 (bsel)

/-- Equality test of two bit lists, all cases written out. -/
def beqL : List Bool -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | false :: l, false :: m => beqL l m
  | false :: _, true :: _ => false
  | true :: _, false :: _ => false
  | true :: l, true :: m => beqL l m

theorem beqL_eq : forall (l m : List Bool), beqL l m = true -> l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | false :: l, false :: m, h => congrArg (List.cons false) (beqL_eq l m h)
  | false :: _, true :: _, h => by cases h
  | true :: _, false :: _, h => by cases h
  | true :: l, true :: m, h => congrArg (List.cons true) (beqL_eq l m h)

theorem beqL_self : forall (l : List Bool), beqL l l = true
  | [] => rfl
  | false :: l => beqL_self l
  | true :: l => beqL_self l

structure CmpAt (q : List IIns) (o a b yes no : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a (o + 1) (o + 2) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.pop b yes no no))
  i2 : inthI q (o + 2) = some (.base (.pop b no o no))
  i3 : inthI q (o + 3) = some (.base (.pop b no no o))

theorem e_st (n : Nat) (N : Nat) (h : N <= 2 * n + 2) : 1 + (1 + N) <= 2 * (n + 1) + 2 := by
  have e : 2 * (n + 1) + 2 = 1 + (1 + (2 * n + 2)) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left h 1) 1

theorem le22 (n : Nat) : 1 + 1 <= 2 * n + 2 := Nat.le_add_left 2 (2 * n)

theorem cmp_run (xs : List (List Bool)) (q : List IIns) (o a b yes no : Nat) (he : CmpAt q o a b yes no)
    (hba : Nat.beq b a = false) :
    forall (la lb : List Bool) (x : Nat -> List Bool), x a = la -> x b = lb ->
      Exists fun N => Exists fun y => N <= 2 * la.length + 2 /\ IRuns xs q N o x (bsel (beqL la lb) yes no) y /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> y i = x i
  | [], lb, x, ha, hb => by
    have s1 := irun1_pop_nil xs q o a (o + 1) (o + 2) (o + 3) he.i0 x ha
    cases lb with
    | nil =>
      exact ⟨1 + 1, x, le22 0, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 1) b yes no no he.i1 x hb),
        fun _ _ _ => rfl⟩
    | cons c lb =>
      have s2 := irun1_pop_cons xs q (o + 1) b yes no no he.i1 x c lb hb
      refine ⟨1 + 1, upd x b lb, le22 0, ?_, fun i _ hi => upd_other x b i lb hi⟩
      cases c <;> exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2
  | false :: la, lb, x, ha, hb => by
    have s1 := irun1_pop_cons xs q o a (o + 1) (o + 2) (o + 3) he.i0 x false la ha
    let x1 := upd x a la
    have hb1 : x1 b = lb := by show upd x a la b = lb; rw [upd_other x a b la hba]; exact hb
    have k1 : forall i, Nat.beq i a = false -> x1 i = x i := fun i hi => upd_other x a i la hi
    cases lb with
    | nil =>
      exact ⟨1 + 1, x1, le22 _, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 2) b no o no he.i2 x1 hb1),
        fun i hi _ => k1 i hi⟩
    | cons c lb =>
      have s2 := irun1_pop_cons xs q (o + 2) b no o no he.i2 x1 c lb hb1
      let x2 := upd x1 b lb
      have k2 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> x2 i = x i :=
        fun i hi hj => by show upd x1 b lb i = x i; rw [upd_other x1 b i lb hj]; exact k1 i hi
      cases c with
      | true => exact ⟨1 + 1, x2, le22 _, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2, k2⟩
      | false =>
        have ha2 : x2 a = la := by
          show upd x1 b lb a = la; rw [upd_other x1 b a lb (Found.Pnp1289.hcd' a b hba)]; exact upd_same x a la
        obtain ⟨N, y, hN, R, k⟩ := cmp_run xs q o a b yes no he hba la lb x2 ha2 (upd_same x1 b lb)
        exact ⟨1 + (1 + N), y, e_st _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          fun i hi hj => by rw [k i hi hj]; exact k2 i hi hj⟩
  | true :: la, lb, x, ha, hb => by
    have s1 := irun1_pop_cons xs q o a (o + 1) (o + 2) (o + 3) he.i0 x true la ha
    let x1 := upd x a la
    have hb1 : x1 b = lb := by show upd x a la b = lb; rw [upd_other x a b la hba]; exact hb
    have k1 : forall i, Nat.beq i a = false -> x1 i = x i := fun i hi => upd_other x a i la hi
    cases lb with
    | nil =>
      exact ⟨1 + 1, x1, le22 _, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 3) b no no o he.i3 x1 hb1),
        fun i hi _ => k1 i hi⟩
    | cons c lb =>
      have s2 := irun1_pop_cons xs q (o + 3) b no no o he.i3 x1 c lb hb1
      let x2 := upd x1 b lb
      have k2 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> x2 i = x i :=
        fun i hi hj => by show upd x1 b lb i = x i; rw [upd_other x1 b i lb hj]; exact k1 i hi
      cases c with
      | false => exact ⟨1 + 1, x2, le22 _, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2, k2⟩
      | true =>
        have ha2 : x2 a = la := by
          show upd x1 b lb a = la; rw [upd_other x1 b a lb (Found.Pnp1289.hcd' a b hba)]; exact upd_same x a la
        obtain ⟨N, y, hN, R, k⟩ := cmp_run xs q o a b yes no he hba la lb x2 ha2 (upd_same x1 b lb)
        exact ⟨1 + (1 + N), y, e_st _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          fun i hi hj => by rw [k i hi hj]; exact k2 i hi hj⟩

end Found.Pnp1293

#print axioms Found.Pnp1293.beqL_eq
#print axioms Found.Pnp1293.beqL_self
#print axioms Found.Pnp1293.e_st
#print axioms Found.Pnp1293.le22
#print axioms Found.Pnp1293.cmp_run
