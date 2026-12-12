/-
  T330 piece 850. found/Pnp850 -- copying a unary register (route (a)-2, route R1: the fetch of
  Pnp847 uses up its counter, so the pc is copied before it is used).

  SplAt q o a b c e: at o a pop of a (empty or 0 goes to e), pushes of true on b and on c at o + 1
  and o + 2, and a jump back to o at o + 3. From a = d ones the loop ends at e within 4 d + 1 steps
  with a empty and d ones pushed on b and on c (spl_run). DupAt puts this loop at o (exit o + 4)
  and the transfer of Pnp835 from c back to a at o + 4 (exit o + 7): from a = d ones and c empty,
  the run reaches o + 7 within 7 d + 2 steps with a again d ones, d ones pushed on b, c empty and
  the other registers kept (dup_run).
    * SplAt, DupAt; spl_run, dup_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp835
import found.Pnp785
import lib.Semi

namespace Found.Pnp850

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs trs_snoc)
open Found.Pnp831 (beq_symm)
open Found.Pnp835 (TrAt tr_run)

structure SplAt (q : List IIns) (o a b c e : Nat) : Prop where
  p0 : inthI q o = some (.base (.pop a e e (o + 1)))
  p1 : inthI q (o + 1) = some (.base (.push b true))
  p2 : inthI q (o + 2) = some (.base (.push c true))
  p3 : inthI q (o + 3) = some (.base (.jmp o))

theorem spl_run (xs : List (List Bool)) (q : List IIns) (o a b c e : Nat) (h : SplAt q o a b c e)
    (hab : Nat.beq a b = false) (hac : Nat.beq a c = false) (hbc : Nat.beq b c = false) :
    forall (d : Nat) (x : Nat -> List Bool), x a = trs d ->
      Exists fun y => IRuns xs q (4 * d + 1) o x e y /\ y a = [] /\ y b = trs d ++ x b /\ y c = trs d ++ x c /\
        forall r, Nat.beq r a = false -> Nat.beq r b = false -> Nat.beq r c = false -> y r = x r
  | 0, x, ha => ⟨x, irun1_pop_nil xs q o a e e (o + 1) h.p0 x ha, ha, rfl, rfl, fun _ _ _ _ => rfl⟩
  | d + 1, x, ha => by
    have r0 := irun1_pop_cons xs q o a e e (o + 1) h.p0 x true (trs d) ha
    let x1 := upd x a (trs d)
    have r1 := irun1_push xs q (o + 1) b true h.p1 x1
    let x2 := upd x1 b (true :: x1 b)
    have r2 := irun1_push xs q (o + 1 + 1) c true h.p2 x2
    let x3 := upd x2 c (true :: x2 c)
    have r3 := irun1_jmp xs q (o + 1 + 1 + 1) o h.p3 x3
    have x3a : x3 a = trs d := by
      show upd x2 c (true :: x2 c) a = trs d
      rw [upd_other x2 c a _ hac]
      show upd x1 b (true :: x1 b) a = trs d
      rw [upd_other x1 b a _ hab]
      exact upd_same x a _
    obtain ⟨y, R, ya, yb, yc, yk⟩ := spl_run xs q o a b c e h hab hac hbc d x3 x3a
    have x3b : x3 b = true :: x b := by
      show upd x2 c (true :: x2 c) b = _
      rw [upd_other x2 c b _ hbc]
      show upd x1 b (true :: x1 b) b = _
      rw [upd_same]
      show true :: upd x a (trs d) b = _
      rw [upd_other x a b _ (beq_symm a b hab)]
    have x3c : x3 c = true :: x c := by
      show upd x2 c (true :: x2 c) c = _
      rw [upd_same]
      show true :: upd x1 b (true :: x1 b) c = _
      rw [upd_other x1 b c _ (beq_symm b c hbc)]
      show true :: upd x a (trs d) c = _
      rw [upd_other x a c _ (beq_symm a c hac)]
    have e4 : 4 * (d + 1) + 1 = 1 + 1 + 1 + 1 + (4 * d + 1) := by
      rw [Nat.mul_succ, Nat.add_comm (4 * d) 4, Nat.add_assoc]
    refine ⟨y, ?_, ya, ?_, ?_, ?_⟩
    · rw [e4]
      exact iruns_seq xs q _ _ o o e x x3 y
        (iruns_seq xs q _ _ o (o + 1 + 1 + 1) o x x3 x3
          (iruns_seq xs q _ _ o (o + 1 + 1) (o + 1 + 1 + 1) x x2 x3
            (iruns_seq xs q 1 1 o (o + 1) (o + 1 + 1) x x1 x2 r0 r1) r2) r3) R
    · rw [yb, x3b, trs_snoc]
    · rw [yc, x3c, trs_snoc]
    · intro r ra rb rc
      rw [yk r ra rb rc]
      show upd x2 c (true :: x2 c) r = x r
      rw [upd_other x2 c r _ rc]
      show upd x1 b (true :: x1 b) r = x r
      rw [upd_other x1 b r _ rb]
      exact upd_other x a r _ ra

structure DupAt (q : List IIns) (o a b c : Nat) : Prop where
  sp : SplAt q o a b c (o + 4)
  tr : TrAt q (o + 4) c a (o + 7)

theorem dup_run (xs : List (List Bool)) (q : List IIns) (o a b c : Nat) (h : DupAt q o a b c)
    (hab : Nat.beq a b = false) (hac : Nat.beq a c = false) (hbc : Nat.beq b c = false)
    (d : Nat) (x : Nat -> List Bool) (ha : x a = trs d) (hc : x c = []) :
    Exists fun y => IRuns xs q (7 * d + 2) o x (o + 7) y /\ y a = trs d /\ y b = trs d ++ x b /\ y c = [] /\
      forall r, Nat.beq r a = false -> Nat.beq r b = false -> Nat.beq r c = false -> y r = x r := by
  obtain ⟨y1, R1, a1, b1, c1, k1⟩ := spl_run xs q o a b c (o + 4) h.sp hab hac hbc d x ha
  obtain ⟨y, R2, yc, ya, yk⟩ := tr_run xs q (o + 4) c a (o + 7) h.tr (beq_symm a c hac) d y1
    (by rw [c1, hc, Found.Pnp785.app_nil'])
  have e7 : 7 * d + 2 = 4 * d + 1 + (3 * d + 1) := by lib_nat
  refine ⟨y, by rw [e7]; exact iruns_seq xs q _ _ o (o + 4) (o + 7) x y1 y R1 R2, ?_, ?_, yc, ?_⟩
  · rw [ya, a1, Found.Pnp785.app_nil']
  · rw [yk b hbc (beq_symm a b hab), b1]
  · intro r ra rb rc
    rw [yk r rc ra]
    exact k1 r ra rb rc

end Found.Pnp850

#print axioms Found.Pnp850.spl_run
#print axioms Found.Pnp850.dup_run
