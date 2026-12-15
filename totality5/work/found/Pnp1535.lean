/-
  T330 piece 1535. found/Pnp1535 -- comparing two binary numbers by value (route (a)-2, PNP_MAP note
  91 progress 168, step (c2-c)): sums made by the adder of Pnp1302 can carry trailing zero bits, so
  the skeleton entry check compares values, not bit lists. eqV l m compares the bits of l and m
  (least significant first) and, when one list ends, asks the rest of the other to be all zero (zF).
  eqV_sound: eqV l m = true gives binV l = binV m. EqVAt q o a b Y Nn is five pop instructions; eqv_run:
  from l in a and m in b the run ends at bsel (eqV l m) Y Nn, with a and b empty when it accepts and
  every other register as at the start.

  zF, eqV, EqVAt; zF_val, eqV_sound, tailB_run, tailA_run, eqv_run.
    * eqV, EqVAt; eqV_sound, eqv_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp801

namespace Found.Pnp1535

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)

/-- All bits are zero. -/
def zF : List Bool -> Bool
  | [] => true
  | false :: l => zF l
  | true :: _ => false

/-- Equal values, least significant bit first. -/
def eqV : List Bool -> List Bool -> Bool
  | [], m => zF m
  | false :: l, [] => zF l
  | true :: _, [] => false
  | false :: l, false :: m => eqV l m
  | false :: _, true :: _ => false
  | true :: _, false :: _ => false
  | true :: l, true :: m => eqV l m

theorem zF_val : forall l : List Bool, zF l = true -> binV l = 0
  | [], _ => rfl
  | false :: l, h => by
    show 2 * binV l = 0
    rw [zF_val l h]
  | true :: _, h => nomatch h

theorem eqV_sound : forall l m : List Bool, eqV l m = true -> binV l = binV m
  | [], m, h => (zF_val m h).symm
  | false :: l, [], h => by
    show 2 * binV l = 0
    rw [zF_val l h]
  | true :: _, [], h => nomatch h
  | false :: l, false :: m, h => by
    show 2 * binV l = 2 * binV m
    rw [eqV_sound l m h]
  | false :: _, true :: _, h => nomatch h
  | true :: _, false :: _, h => nomatch h
  | true :: l, true :: m, h => by
    show 2 * binV l + 1 = 2 * binV m + 1
    rw [eqV_sound l m h]

theorem ff {P : Prop} (h : false = true) : P := nomatch h

/-- The value compare gadget. -/
structure EqVAt (q : List IIns) (o a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a (o + 1) (o + 2) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.pop b Y (o + 1) Nn))
  i2 : inthI q (o + 2) = some (.base (.pop b (o + 4) o Nn))
  i3 : inthI q (o + 3) = some (.base (.pop b Nn Nn o))
  i4 : inthI q (o + 4) = some (.base (.pop a Y (o + 4) Nn))

/-- The tail of b once a has ended. -/
theorem tailB_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : EqVAt q o a b Y Nn) :
    forall (m : List Bool) (x : Nat -> List Bool), x b = m ->
      Exists fun N => Exists fun y => IRuns xs q N (o + 1) x (bsel (zF m) Y Nn) y /\
        (zF m = true -> y b = []) /\ forall i, Nat.beq i b = false -> y i = x i
  | [], x, hx => ⟨1, x, irun1_pop_nil xs q (o + 1) b Y (o + 1) Nn he.i1 x hx, fun _ => hx, fun _ _ => rfl⟩
  | false :: m, x, hx => by
    have R0 := irun1_pop_cons xs q (o + 1) b Y (o + 1) Nn he.i1 x false m hx
    obtain ⟨N, y, R, hb, fr⟩ := tailB_run xs q o a b Y Nn he m (upd x b m) (upd_same x b m)
    exact ⟨_, y, iruns_seq xs q 1 N _ _ _ _ _ _ R0 R, hb, fun i hi => (fr i hi).trans (upd_other x b i m hi)⟩
  | true :: m, x, hx => ⟨1, _, irun1_pop_cons xs q (o + 1) b Y (o + 1) Nn he.i1 x true m hx, fun h => ff h,
      fun i hi => upd_other x b i m hi⟩

/-- The tail of a once b has ended. -/
theorem tailA_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : EqVAt q o a b Y Nn) :
    forall (l : List Bool) (x : Nat -> List Bool), x a = l ->
      Exists fun N => Exists fun y => IRuns xs q N (o + 4) x (bsel (zF l) Y Nn) y /\
        (zF l = true -> y a = []) /\ forall i, Nat.beq i a = false -> y i = x i
  | [], x, hx => ⟨1, x, irun1_pop_nil xs q (o + 4) a Y (o + 4) Nn he.i4 x hx, fun _ => hx, fun _ _ => rfl⟩
  | false :: l, x, hx => by
    have R0 := irun1_pop_cons xs q (o + 4) a Y (o + 4) Nn he.i4 x false l hx
    obtain ⟨N, y, R, ha, fr⟩ := tailA_run xs q o a b Y Nn he l (upd x a l) (upd_same x a l)
    exact ⟨_, y, iruns_seq xs q 1 N _ _ _ _ _ _ R0 R, ha, fun i hi => (fr i hi).trans (upd_other x a i l hi)⟩
  | true :: l, x, hx => ⟨1, _, irun1_pop_cons xs q (o + 4) a Y (o + 4) Nn he.i4 x true l hx, fun h => ff h,
      fun i hi => upd_other x a i l hi⟩

/-- The value compare run. -/
theorem eqv_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : EqVAt q o a b Y Nn)
    (hab : Nat.beq a b = false) (hba : Nat.beq b a = false) :
    forall (l m : List Bool) (x : Nat -> List Bool), x a = l -> x b = m ->
      Exists fun N => Exists fun y => IRuns xs q N o x (bsel (eqV l m) Y Nn) y /\
        (eqV l m = true -> y a = [] /\ y b = []) /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> y i = x i
  | [], m, x, ha, hb => by
    have R0 := irun1_pop_nil xs q o a (o + 1) (o + 2) (o + 3) he.i0 x ha
    obtain ⟨N, y, R, yb, fr⟩ := tailB_run xs q o a b Y Nn he m x hb
    exact ⟨_, y, iruns_seq xs q 1 N _ _ _ _ _ _ R0 R, fun h => ⟨(fr a hab).trans ha, yb h⟩, fun i ia ib => fr i ib⟩
  | false :: l, m, x, ha, hb => by
    have R0 := irun1_pop_cons xs q o a (o + 1) (o + 2) (o + 3) he.i0 x false l ha
    have b1 : upd x a l b = m := (upd_other x a b l hba).trans hb
    cases m with
    | nil =>
      have R1 := irun1_pop_nil xs q (o + 2) b (o + 4) o Nn he.i2 (upd x a l) b1
      obtain ⟨N, y, R, ya, fr⟩ := tailA_run xs q o a b Y Nn he l (upd x a l) (upd_same x a l)
      exact ⟨_, y, iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R,
        fun h => ⟨ya h, (fr b hba).trans b1⟩, fun i ia _ => (fr i ia).trans (upd_other x a i l ia)⟩
    | cons c m =>
      cases c with
      | false =>
        have R1 := irun1_pop_cons xs q (o + 2) b (o + 4) o Nn he.i2 (upd x a l) false m b1
        obtain ⟨N, y, R, acc, fr⟩ := eqv_run xs q o a b Y Nn he hab hba l m (upd (upd x a l) b m)
          ((upd_other _ b a m hab).trans (upd_same x a l)) (upd_same _ b m)
        exact ⟨_, y, iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R, acc,
          fun i ia ib => (fr i ia ib).trans ((upd_other _ b i m ib).trans (upd_other x a i l ia))⟩
      | true =>
        have R1 := irun1_pop_cons xs q (o + 2) b (o + 4) o Nn he.i2 (upd x a l) true m b1
        exact ⟨_, _, iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1, fun h => ff h,
          fun i ia ib => (upd_other _ b i m ib).trans (upd_other x a i l ia)⟩
  | true :: l, m, x, ha, hb => by
    have R0 := irun1_pop_cons xs q o a (o + 1) (o + 2) (o + 3) he.i0 x true l ha
    have b1 : upd x a l b = m := (upd_other x a b l hba).trans hb
    cases m with
    | nil =>
      have R1 := irun1_pop_nil xs q (o + 3) b Nn Nn o he.i3 (upd x a l) b1
      exact ⟨_, _, iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1, fun h => ff h,
        fun i ia _ => upd_other x a i l ia⟩
    | cons c m =>
      cases c with
      | false =>
        have R1 := irun1_pop_cons xs q (o + 3) b Nn Nn o he.i3 (upd x a l) false m b1
        exact ⟨_, _, iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1, fun h => ff h,
          fun i ia ib => (upd_other _ b i m ib).trans (upd_other x a i l ia)⟩
      | true =>
        have R1 := irun1_pop_cons xs q (o + 3) b Nn Nn o he.i3 (upd x a l) true m b1
        obtain ⟨N, y, R, acc, fr⟩ := eqv_run xs q o a b Y Nn he hab hba l m (upd (upd x a l) b m)
          ((upd_other _ b a m hab).trans (upd_same x a l)) (upd_same _ b m)
        exact ⟨_, y, iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R, acc,
          fun i ia ib => (fr i ia ib).trans ((upd_other _ b i m ib).trans (upd_other x a i l ia))⟩

end Found.Pnp1535

#print axioms Found.Pnp1535.zF_val
#print axioms Found.Pnp1535.eqV_sound
#print axioms Found.Pnp1535.ff
#print axioms Found.Pnp1535.tailB_run
#print axioms Found.Pnp1535.tailA_run
#print axioms Found.Pnp1535.eqv_run
