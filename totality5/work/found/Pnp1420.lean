/-
  T330 piece 1420. found/Pnp1420 -- moving a register (route (a)-2, step (viii), PNP_MAP note 91
  progress 82): the window record check moves the outputs of the claim readers (Pnp1417) out of the
  way before the next read. MvcAt q o a b t e copies a onto b (CopyAt, Pnp1294, temporary t) and clears
  a (ClrAt, Pnp861). mvc_run: from a holding la, b holding lb and t empty it ends at e within
  8 |la| + 3 steps with b holding la ++ lb and a, t empty, keeping every register other than a, b, t).

  MvcAt; mvc_run.
    * MvcAt; mvc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1419

namespace Found.Pnp1420

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1294 (CopyAt copy_run)
open Found.Pnp861 (ClrAt clr_run)

structure MvcAt (q : List IIns) (o a b t e a1 : Nat) : Prop where
  cp : CopyAt q o a b t a1
  cl : ClrAt q a1 a e

theorem mvc_run (xs : List (List Bool)) (q : List IIns) (o a b t e a1 : Nat) (he : MvcAt q o a b t e a1)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false)
    (la lb : List Bool) (x : Nat -> List Bool) (ha : x a = la) (hb : x b = lb) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 8 * la.length + 3 /\ IRuns xs q N o x e y /\
      y a = [] /\ y b = la ++ lb /\ y t = [] /\
      forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> y i = x i := by
  have hba : Nat.beq b a = false := Found.Pnp1289.hcd' _ _ hab
  have hta : Nat.beq t a = false := Found.Pnp1289.hcd' _ _ hat
  obtain ⟨N1, y1, b1, R1, a1', c1, t1, k1⟩ := copy_run xs q o a b t a1 he.cp hat hbt hab hba hta la lb x ha hb ht
  obtain ⟨y, R2, ya, yk⟩ := clr_run xs q a1 a e he.cl la y1 a1'
  refine ⟨N1 + (la.length + 1), y, ?_, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 R2, ya, ?_, ?_, ?_⟩
  · have e : 8 * la.length + 3 = (7 * la.length + 2) + (la.length + 1) := by lib_nat
    rw [e]; exact Nat.add_le_add_right b1 _
  · rw [yk b hba]; exact c1
  · rw [yk t hta]; exact t1
  · intro i hia hib hit
    rw [yk i hia]; exact k1 i hia hib hit

end Found.Pnp1420

#print axioms Found.Pnp1420.mvc_run
