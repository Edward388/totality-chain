/-
  T330 piece 835. found/Pnp835 -- moving ones between registers (route (a)-2, route R1: restoring
  the unary width register W from the ones saved while skipping a record).

  TrAt q o a b e: at o a pop of a (empty or a bit 0 goes to e, a 1 goes on), at o + 1 a push of
  true on b, at o + 2 a jump back to o. From a = trs d the loop ends at e within 3 d + 1 steps
  with a empty, d trues pushed on b and the other registers kept (tr_run). Ones concatenate:
  trs d ++ trs m = trs (d + m) (trs_app).
    * TrAt; trs_app, tr_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp832

namespace Found.Pnp835

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs trs_snoc)
open Found.Pnp831 (beq_symm)

structure TrAt (q : List IIns) (o a b e : Nat) : Prop where
  p0 : inthI q o = some (.base (.pop a e e (o + 1)))
  p1 : inthI q (o + 1) = some (.base (.push b true))
  p2 : inthI q (o + 2) = some (.base (.jmp o))

theorem trs_app : forall d m : Nat, trs d ++ trs m = trs (d + m)
  | 0, m => by rw [Nat.zero_add]; rfl
  | d + 1, m => by
    show true :: (trs d ++ trs m) = trs (d + 1 + m)
    rw [trs_app d m, Nat.add_right_comm]
    rfl

theorem tr_run (xs : List (List Bool)) (q : List IIns) (o a b e : Nat) (h : TrAt q o a b e) (hab : Nat.beq a b = false) :
    forall (d : Nat) (x : Nat -> List Bool), x a = trs d ->
      Exists fun y => IRuns xs q (3 * d + 1) o x e y /\ y a = [] /\ y b = trs d ++ x b /\
        forall r, Nat.beq r a = false -> Nat.beq r b = false -> y r = x r
  | 0, x, ha => ⟨x, irun1_pop_nil xs q o a e e (o + 1) h.p0 x ha, ha, rfl, fun _ _ _ => rfl⟩
  | d + 1, x, ha => by
    have r0 := irun1_pop_cons xs q o a e e (o + 1) h.p0 x true (trs d) ha
    let x1 := upd x a (trs d)
    have r1 := irun1_push xs q (o + 1) b true h.p1 x1
    let x2 := upd x1 b (true :: x1 b)
    have r2 := irun1_jmp xs q (o + 1 + 1) o h.p2 x2
    have x2a : x2 a = trs d := by
      show upd x1 b (true :: x1 b) a = trs d
      rw [upd_other x1 b a _ hab]
      exact upd_same x a _
    obtain ⟨y, R, ya, yb, yk⟩ := tr_run xs q o a b e h hab d x2 x2a
    have x2b : x2 b = true :: x b := by
      show upd x1 b (true :: x1 b) b = true :: x b
      rw [upd_same]
      show true :: upd x a (trs d) b = true :: x b
      rw [upd_other x a b _ (beq_symm a b hab)]
    have e3 : 3 * (d + 1) + 1 = 1 + 1 + 1 + (3 * d + 1) := by
      rw [Nat.mul_succ, Nat.add_comm (3 * d) 3, Nat.add_assoc]
    refine ⟨y, ?_, ya, ?_, ?_⟩
    · rw [e3]
      exact iruns_seq xs q _ _ o o e x x2 y
        (iruns_seq xs q _ _ o (o + 1 + 1) o x x2 x2
          (iruns_seq xs q 1 1 o (o + 1) (o + 1 + 1) x x1 x2 r0 r1) r2) R
    · rw [yb, x2b, trs_snoc]
    · intro r ra rb
      rw [yk r ra rb]
      show upd x1 b (true :: x1 b) r = x r
      rw [upd_other x1 b r _ rb]
      exact upd_other x a r _ ra

end Found.Pnp835

#print axioms Found.Pnp835.trs_app
#print axioms Found.Pnp835.tr_run
