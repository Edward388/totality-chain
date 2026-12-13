/-
  T330 piece 1402. found/Pnp1402 -- equality of values on the tape (route (a)-2, step (viii), PNP_MAP
  note 91 progress 79): fields are read in a fixed width with zero bits at the top, so comparisons must
  be of values, not of lists. eqzB l m compares two least-significant-first lists allowing zero bits
  at the end of either; eqzB_sound / eqzB_comp: it holds exactly when binV l = binV m. EqZAt q o a b Y
  Nn pops a and b together while the bits agree; when one of them empties, the rest of the other must
  be zero bits (zero_run, Pnp1354). eqz_run: it ends at bsel (eqzB la lb) Y Nn within
  la.length + lb.length + 2 steps, keeping every register other than a and b).

  eqzB, EqZAt; eqzB_sound, eqzB_comp, eqz_run.
    * eqzB, EqZAt; eqzB_sound, eqzB_comp, eqz_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1401

namespace Found.Pnp1402

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp70 (bsel)
open Found.Pnp1354 (allF zero_run)

def eqzB : List Bool -> List Bool -> Bool
  | [], m => allF m
  | x :: l, [] => allF (x :: l)
  | false :: l, false :: m => eqzB l m
  | true :: l, true :: m => eqzB l m
  | false :: _, true :: _ => false
  | true :: _, false :: _ => false

theorem eqzB_sound : forall (l m : List Bool), eqzB l m = true -> binV l = binV m
  | [], m, h => (Found.Pnp1356.allF_val m h).symm
  | x :: l, [], h => Found.Pnp1356.allF_val (x :: l) h
  | false :: l, false :: m, h => by show 2 * binV l = 2 * binV m; rw [eqzB_sound l m h]
  | true :: l, true :: m, h => by show 2 * binV l + 1 = 2 * binV m + 1; rw [eqzB_sound l m h]
  | false :: _, true :: _, h => nomatch h
  | true :: _, false :: _, h => nomatch h

theorem eqzB_comp : forall (l m : List Bool), binV l = binV m -> eqzB l m = true
  | [], m, h => Found.Pnp1356.val_allF m h.symm
  | x :: l, [], h => Found.Pnp1356.val_allF (x :: l) h
  | false :: l, false :: m, h => eqzB_comp l m (Found.Pnp1378.dbl_inj _ _ h)
  | true :: l, true :: m, h => eqzB_comp l m (Found.Pnp1378.dbl_inj _ _ (Nat.succ.inj h))
  | false :: _, true :: _, h => (Found.Pnp1378.odd_ne _ _ h.symm).elim
  | true :: _, false :: _, h => (Found.Pnp1378.odd_ne _ _ h).elim

structure EqZAt (q : List IIns) (o a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a (o + 3) (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop b (o + 4) o Nn))
  i2 : inthI q (o + 2) = some (.base (.pop b Nn Nn o))
  i3 : inthI q (o + 3) = some (.base (.pop b Y (o + 3) Nn))
  i4 : inthI q (o + 4) = some (.base (.pop a Y (o + 4) Nn))

theorem eqz_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : EqZAt q o a b Y Nn)
    (hba : Nat.beq b a = false) :
    forall (la lb : List Bool) (x : Nat -> List Bool), x a = la -> x b = lb ->
      Exists fun N => Exists fun y => N <= la.length + lb.length + 2 /\ IRuns xs q N o x (bsel (eqzB la lb) Y Nn) y /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> y i = x i
  | [], lb, x, ha, hb => by
    have s0 := irun1_pop_nil xs q o a (o + 3) (o + 1) (o + 2) he.i0 x ha
    obtain ⟨N, y, bN, R, _, k⟩ := zero_run xs q (o + 3) b Y Nn he.i3 lb x hb
    refine ⟨1 + N, y, ?_, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, fun i _ hj => k i hj⟩
    show 1 + N <= 0 + lb.length + 2
    have e : 0 + lb.length + 2 = 1 + (lb.length + 1) := by lib_nat
    rw [e]; exact Nat.add_le_add_left bN 1
  | c :: la, lb, x, ha, hb => by
    have hb1 : upd x a la b = lb := by rw [upd_other x a b la hba]; exact hb
    have ka : forall i, Nat.beq i a = false -> upd x a la i = x i := fun i hi => upd_other x a i la hi
    have c1 : forall (A B N : Nat), N <= A + B + 2 -> 1 + 1 + N <= A + 1 + (B + 1) + 2 := fun A B N h => by
      have e : A + 1 + (B + 1) + 2 = 1 + 1 + (A + B + 2) := by lib_nat
      rw [e]; exact Nat.add_le_add_left h _
    have c2 : forall (A B : Nat), 1 + 1 <= A + 1 + B + 2 := fun A B =>
      Nat.le_trans (Nat.le_add_left 2 (A + 1 + B)) (Nat.le_of_eq (by lib_nat))
    have c3 : forall (A N : Nat), N <= A + 1 -> 1 + 1 + N <= A + 1 + 0 + 2 := fun A N h => by
      have e : A + 1 + 0 + 2 = 1 + 1 + (A + 1) := by lib_nat
      rw [e]; exact Nat.add_le_add_left h _
    cases c with
    | false =>
      have s0 := irun1_pop_cons xs q o a (o + 3) (o + 1) (o + 2) he.i0 x false la ha
      cases lb with
      | nil =>
        have s1 := irun1_pop_nil xs q (o + 1) b (o + 4) o Nn he.i1 _ hb1
        obtain ⟨N, y, bN, R, _, k⟩ := zero_run xs q (o + 4) a Y Nn he.i4 la (upd x a la) (upd_same x a la)
        exact ⟨1 + 1 + N, y, c3 _ _ bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
          fun i hi _ => by rw [k i hi]; exact ka i hi⟩
      | cons e lb =>
        cases e with
        | true =>
          have s1 := irun1_pop_cons xs q (o + 1) b (o + 4) o Nn he.i1 _ true lb hb1
          exact ⟨1 + 1, _, c2 _ _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj => by rw [upd_other _ b i lb hj, ka i hi]⟩
        | false =>
          have s1 := irun1_pop_cons xs q (o + 1) b (o + 4) o Nn he.i1 _ false lb hb1
          have ha2 : upd (upd x a la) b lb a = la := by
            rw [upd_other _ b a lb (Found.Pnp1289.hcd' _ _ hba)]; exact upd_same x a la
          obtain ⟨N, y, bN, R, k⟩ := eqz_run xs q o a b Y Nn he hba la lb _ ha2 (upd_same _ b lb)
          exact ⟨1 + 1 + N, y, c1 _ _ _ bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
            fun i hi hj => by rw [k i hi hj, upd_other _ b i lb hj, ka i hi]⟩
    | true =>
      have s0 := irun1_pop_cons xs q o a (o + 3) (o + 1) (o + 2) he.i0 x true la ha
      cases lb with
      | nil =>
        have s1 := irun1_pop_nil xs q (o + 2) b Nn Nn o he.i2 _ hb1
        exact ⟨1 + 1, _, c2 _ _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1, fun i hi _ => ka i hi⟩
      | cons e lb =>
        cases e with
        | false =>
          have s1 := irun1_pop_cons xs q (o + 2) b Nn Nn o he.i2 _ false lb hb1
          exact ⟨1 + 1, _, c2 _ _, iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1,
            fun i hi hj => by rw [upd_other _ b i lb hj, ka i hi]⟩
        | true =>
          have s1 := irun1_pop_cons xs q (o + 2) b Nn Nn o he.i2 _ true lb hb1
          have ha2 : upd (upd x a la) b lb a = la := by
            rw [upd_other _ b a lb (Found.Pnp1289.hcd' _ _ hba)]; exact upd_same x a la
          obtain ⟨N, y, bN, R, k⟩ := eqz_run xs q o a b Y Nn he hba la lb _ ha2 (upd_same _ b lb)
          exact ⟨1 + 1 + N, y, c1 _ _ _ bN, iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s0 s1) R,
            fun i hi hj => by rw [k i hi hj, upd_other _ b i lb hj, ka i hi]⟩

end Found.Pnp1402

#print axioms Found.Pnp1402.eqzB_sound
#print axioms Found.Pnp1402.eqzB_comp
#print axioms Found.Pnp1402.eqz_run
