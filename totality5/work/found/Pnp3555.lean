/-
  T330 piece 3555. found/Pnp3555 -- H67 route (i), step 8f-5b-4c: the table scan of the final phase, as a fold.
  The final query of the gap argument (Pnp2810 gap_noU) needs the first point y of the point list where the vote circuit V
  disagrees with the table, or the default point d (Pnp2640 firstD), with its table value. The scan state is
  (found, point, bit, bit at d); one step on the pair (y, b) records y and b at the first disagreement and records b when
  y = d (scS). Folding scS over the pairs (y, f y) of a point list gives firstD f V d (fold_first), and the recorded bit
  is the table value of that point when d is in the list (fold_bit).
    * scS, scF, resP, resB, fold_found, fold_first, fold_dbit, fold_bit.
  CIC dependence: none.
-/
import found.Pnp2640
import found.Pnp1293
import found.Pnp2632
namespace Found.Pnp3555
set_option autoImplicit false
open Found.Pnp2640 (firstD)
open Found.Pnp1293 (beqL beqL_eq beqL_self)
open Found.Pnp2632 (pairsOf)

/-- one scan step on the pair (y, b). -/
def scS (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (s : Prod Bool (Prod (List Bool) (Prod Bool Bool)))
    (p : Prod (List Bool) Bool) : Prod Bool (Prod (List Bool) (Prod Bool Bool)) :=
  cond s.1 (true, s.2.1, s.2.2.1, cond (beqL p.1 d) p.2 s.2.2.2)
    (cond (Nat.beq (cond (Found.Pnp2600.votes p.1 V) 1 0) (cond p.2 1 0))
      (false, s.2.1, s.2.2.1, cond (beqL p.1 d) p.2 s.2.2.2)
      (true, p.1, p.2, cond (beqL p.1 d) p.2 s.2.2.2))

/-- the scan over a pair list. -/
def scF (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) :
    Prod Bool (Prod (List Bool) (Prod Bool Bool)) -> List (Prod (List Bool) Bool) -> Prod Bool (Prod (List Bool) (Prod Bool Bool))
  | s, [] => s
  | s, p :: ps => scF V d (scS V d s p) ps

/-- the point and the bit the scan reports. -/
def resP (d : List Bool) (s : Prod Bool (Prod (List Bool) (Prod Bool Bool))) : List Bool := cond s.1 s.2.1 d
def resB (s : Prod Bool (Prod (List Bool) (Prod Bool Bool))) : Bool := cond s.1 s.2.2.1 s.2.2.2

/-- once found, the point and bit stay. -/
theorem fold_found (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) :
    forall (ps : List (Prod (List Bool) Bool)) (y : List Bool) (b c : Bool),
      (scF V d (true, y, b, c) ps).1 = true /\ (scF V d (true, y, b, c) ps).2.1 = y /\ (scF V d (true, y, b, c) ps).2.2.1 = b
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | _ :: ps, y, b, _ => fold_found V d ps y b _

/-- the bit at d after one step. -/
theorem scS_d (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (t : Prod Bool (Prod (List Bool) (Prod Bool Bool)))
    (p : Prod (List Bool) Bool) : (scS V d t p).2.2.2 = cond (beqL p.1 d) p.2 t.2.2.2 := by
  obtain ⟨a, r⟩ := t
  cases a with
  | true => rfl
  | false =>
    show (cond (Nat.beq (cond (Found.Pnp2600.votes p.1 V) 1 0) (cond p.2 1 0))
      ((false, r.1, r.2.1, cond (beqL p.1 d) p.2 r.2.2) : Prod Bool (Prod (List Bool) (Prod Bool Bool)))
      (true, p.1, p.2, cond (beqL p.1 d) p.2 r.2.2)).2.2.2 = _
    cases Nat.beq (cond (Found.Pnp2600.votes p.1 V) 1 0) (cond p.2 1 0) <;> rfl

/-- **the scan finds firstD.** -/
theorem fold_first (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (f : List Bool -> Bool) :
    forall (ys : List (List Bool)) (y : List Bool) (b c : Bool),
      resP d (scF V d (false, y, b, c) (pairsOf f ys)) = firstD f V d ys /\
      (resB (scF V d (false, y, b, c) (pairsOf f ys)) = f (resP d (scF V d (false, y, b, c) (pairsOf f ys))) \/
        (scF V d (false, y, b, c) (pairsOf f ys)).1 = false)
  | [], _, _, _ => ⟨rfl, Or.inr rfl⟩
  | z :: ys, y, b, c => by
    show resP d (scF V d (scS V d (false, y, b, c) (z, f z)) (pairsOf f ys)) =
        cond (Nat.beq (cond (Found.Pnp2600.votes z V) 1 0) (cond (f z) 1 0)) (firstD f V d ys) z /\
      (resB (scF V d (scS V d (false, y, b, c) (z, f z)) (pairsOf f ys)) =
          f (resP d (scF V d (scS V d (false, y, b, c) (z, f z)) (pairsOf f ys))) \/
        (scF V d (scS V d (false, y, b, c) (z, f z)) (pairsOf f ys)).1 = false)
    cases hm : Nat.beq (cond (Found.Pnp2600.votes z V) 1 0) (cond (f z) 1 0) with
    | true =>
      have e : scS V d (false, y, b, c) (z, f z) = (false, y, b, cond (beqL z d) (f z) c) := by
        show cond (Nat.beq (cond (Found.Pnp2600.votes z V) 1 0) (cond (f z) 1 0)) _ _ = _
        rw [hm]; rfl
      rw [e]
      exact fold_first V d f ys y b _
    | false =>
      have e : scS V d (false, y, b, c) (z, f z) = (true, z, f z, cond (beqL z d) (f z) c) := by
        show cond (Nat.beq (cond (Found.Pnp2600.votes z V) 1 0) (cond (f z) 1 0)) _ _ = _
        rw [hm]; rfl
      rw [e]
      have ⟨h1, h2, h3⟩ := fold_found V d (pairsOf f ys) z (f z) (cond (beqL z d) (f z) c)
      have r1 : resP d (scF V d (true, z, f z, cond (beqL z d) (f z) c) (pairsOf f ys)) = z := by
        show cond _ _ d = z
        rw [h1, h2]; rfl
      refine ⟨r1, Or.inl ?_⟩
      rw [r1]
      show cond _ _ _ = f z
      rw [h1, h3]; rfl

/-- membership as a Bool. -/
def memB (d : List Bool) : List (List Bool) -> Bool
  | [] => false
  | y :: ys => beqL y d || memB d ys

/-- the bit at d is recorded when d is in the list. -/
theorem fold_dbit (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (f : List Bool -> Bool) :
    forall (ys : List (List Bool)) (s : Prod Bool (Prod (List Bool) (Prod Bool Bool))), memB d ys = true ->
      (scF V d s (pairsOf f ys)).2.2.2 = f d
  | [], _, h => by cases h
  | z :: ys, s, h => by
    cases hr : memB d ys with
    | true => exact fold_dbit V d f ys _ hr
    | false =>
      have hz : beqL z d = true := by
        cases hb : beqL z d with
        | true => rfl
        | false => rw [show memB d (z :: ys) = (beqL z d || memB d ys) from rfl, hb, hr] at h; cases h
      have ez : z = d := beqL_eq z d hz
      have keep : forall (ws : List (List Bool)) (t : Prod Bool (Prod (List Bool) (Prod Bool Bool))), memB d ws = false ->
          (scF V d t (pairsOf f ws)).2.2.2 = t.2.2.2 := by
        intro ws
        induction ws with
        | nil => intro t _; rfl
        | cons w ws ih =>
          intro t hw
          have hw1 : beqL w d = false := by
            cases hb : beqL w d with
            | false => rfl
            | true => rw [show memB d (w :: ws) = (beqL w d || memB d ws) from rfl, hb] at hw; cases hw
          have hw2 : memB d ws = false := by
            cases hb : memB d ws with
            | false => rfl
            | true => rw [show memB d (w :: ws) = (beqL w d || memB d ws) from rfl, hb, hw1] at hw; cases hw
          show (scF V d (scS V d t (w, f w)) (pairsOf f ws)).2.2.2 = t.2.2.2
          rw [ih _ hw2, scS_d]
          show cond (beqL w d) (f w) t.2.2.2 = t.2.2.2
          rw [hw1]; rfl
      show (scF V d (scS V d s (z, f z)) (pairsOf f ys)).2.2.2 = f d
      rw [keep ys _ hr]
      rw [scS_d]
      show cond (beqL z d) (f z) s.2.2.2 = f d
      rw [hz, ez]; rfl

/-- **the reported bit is the table value of the reported point, when d is in the list.** -/
theorem fold_bit (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (f : List Bool -> Bool)
    (ys : List (List Bool)) (y : List Bool) (b c : Bool) (hd : memB d ys = true) :
    resB (scF V d (false, y, b, c) (pairsOf f ys)) = f (resP d (scF V d (false, y, b, c) (pairsOf f ys))) := by
  cases (fold_first V d f ys y b c).2 with
  | inl h => exact h
  | inr h =>
    show cond _ _ _ = f (cond _ _ d)
    rw [h]
    exact fold_dbit V d f ys _ hd

end Found.Pnp3555

#print axioms Found.Pnp3555.fold_found
#print axioms Found.Pnp3555.scS_d
#print axioms Found.Pnp3555.fold_first
#print axioms Found.Pnp3555.fold_dbit
#print axioms Found.Pnp3555.fold_bit
