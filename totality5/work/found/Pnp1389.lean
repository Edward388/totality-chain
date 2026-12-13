/-
  T330 piece 1389. found/Pnp1389 -- the either-zero check on the tape (route (a)-2, step (viii),
  PNP_MAP note 91 progress 75; the third conjunct of cntOk, Pnp1382): OrZAt q o a b Y Nn drains
  register a while its bits are false (zero_run, Pnp1354) and goes to Y when it empties; on a true
  bit it drains register b the same way, going to Y when b empties and to Nn on a true bit.
  orz_run: from a holding la and b holding lb it ends at bsel (allF la || allF lb) Y Nn within
  |la| + |lb| + 2 steps, keeping every register other than a and b).

  OrZAt; orz_run.
    * OrZAt; orz_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1388
import found.Pnp1354

namespace Found.Pnp1389

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1354 (allF zero_run)

structure OrZAt (q : List IIns) (o a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop a Y o (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop b Y (o + 1) Nn))

theorem orz_run (xs : List (List Bool)) (q : List IIns) (o a b Y Nn : Nat) (he : OrZAt q o a b Y Nn)
    (la lb : List Bool) (x : Nat -> List Bool) (ha : x a = la) (hb : x b = lb) (hab : Nat.beq b a = false) :
    Exists fun N => Exists fun y => N <= la.length + lb.length + 2 /\
      IRuns xs q N o x (bsel (allF la || allF lb) Y Nn) y /\
      forall i, Nat.beq i a = false -> Nat.beq i b = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, _, k1⟩ := zero_run xs q o a Y (o + 1) he.i0 la x ha
  cases h1 : allF la with
  | true =>
    rw [h1] at R1
    have e : la.length + lb.length + 2 = (la.length + 1) + (lb.length + 1) := by lib_nat
    exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)), R1,
      fun i hi _ => k1 i hi⟩
  | false =>
    rw [h1] at R1
    have hb1 : y1 b = lb := by rw [k1 b hab]; exact hb
    obtain ⟨N2, y2, b2, R2, _, k2⟩ := zero_run xs q (o + 1) b Y Nn he.i1 lb y1 hb1
    refine ⟨N1 + N2, y2, ?_, ?_, fun i hi hj => by rw [k2 i hj, k1 i hi]⟩
    · have e : la.length + lb.length + 2 = (la.length + 1) + (lb.length + 1) := by lib_nat
      rw [e]; exact Nat.add_le_add b1 b2
    · exact iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2

end Found.Pnp1389

#print axioms Found.Pnp1389.orz_run
