/-
  T330 piece 831. found/Pnp831 -- moving a unary count into the position counter (route (a)-2,
  route R1: the simulator skips the rest of a record by walking a unary register of ones, adding
  one to the binary position per one and saving the ones for later).

  MvAt q o a b i t e: at o a pop of a (empty goes to e, a 0 bit also goes to e, a 1 goes on), at
  o + 1 a push of true on b, at o + 2 an INC block on i with spare t, at o + 9 a jump back to o.
  From a = trs d ++ [], the loop ends at e within 12 d + 6 ones (x i) + 1 steps (amortized, less the
  final potential), with a empty, d trues pushed on b, binV i advanced by d, t empty and the other
  registers kept (mv_run).
    * MvAt; mv_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp820

namespace Found.Pnp831

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (incL binV_inc lead)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (trs trs_snoc)
open Found.Pnp819 (ones ones_inc)
open Found.Pnp820 (ar_a ar_b)

structure MvAt (q : List IIns) (o a b i t e : Nat) : Prop where
  pp : inthI q o = some (.base (.pop a e e (o + 1)))
  ps : inthI q (o + 1) = some (.base (.push b true))
  inc : IIncAt q (o + 2) i t
  jb : inthI q (o + 9) = some (.base (.jmp o))

theorem beq_symm (m n : Nat) (h : Nat.beq m n = false) : Nat.beq n m = false := by
  cases e : Nat.beq n m with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e, Found.Pnp10.beq_refl] at h; cases h

theorem mv_run (xs : List (List Bool)) (q : List IIns) (o a b i t e : Nat) (h : MvAt q o a b i t e)
    (hab : Nat.beq a b = false) (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
    (hbi : Nat.beq b i = false) (hbt : Nat.beq b t = false) (hit : Nat.beq i t = false) :
    forall (d : Nat) (x : Nat -> List Bool), x a = trs d -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= 12 * d + 6 * ones (x i) + 1 /\ IRuns xs q N o x e y /\
        y a = [] /\ binV (y i) = binV (x i) + d /\ y b = trs d ++ x b /\ y t = [] /\
        forall r, Nat.beq r a = false -> Nat.beq r b = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r
  | 0, x, ha, ht => by
    have r1 := irun1_pop_nil xs q o a e e (o + 1) h.pp x ha
    refine ⟨1, x, ?_, r1, ha, rfl, rfl, ht, fun _ _ _ _ _ => rfl⟩
    have e1 : 1 + 6 * ones (x i) = 12 * 0 + 6 * ones (x i) + 1 := by
      rw [Nat.add_comm 1, Nat.mul_zero, Nat.zero_add]
    rw [e1]
    exact Nat.le_refl _
  | d + 1, x, ha, ht => by
    have r1 := irun1_pop_cons xs q o a e e (o + 1) h.pp x true (trs d) ha
    let x1 := upd x a (trs d)
    have r2 := irun1_push xs q (o + 1) b true h.ps x1
    let x2 := upd x1 b (true :: x1 b)
    have x1b : x1 b = x b := upd_other x a b _ (beq_symm a b hab)
    have x1i : x1 i = x i := upd_other x a i _ (beq_symm a i hai)
    have x1t : x1 t = [] := (upd_other x a t _ (beq_symm a t hat)).trans ht
    have x2i : x2 i = x i := (upd_other x1 b i _ (beq_symm b i hbi)).trans x1i
    have x2t : x2 t = [] := (upd_other x1 b t _ (beq_symm b t hbt)).trans x1t
    obtain ⟨N3, y3, b3, r3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc hit (x i) x2 x2i x2t
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.jb y3
    have y3a : y3 a = trs d := by
      rw [k3 a hai hat]
      show upd x1 b (true :: x1 b) a = trs d
      rw [upd_other x1 b a _ hab]
      exact upd_same x a _
    have y3b : y3 b = true :: x b := by
      rw [k3 b hbi hbt]
      show upd x1 b (true :: x1 b) b = true :: x b
      rw [upd_same, x1b]
    obtain ⟨N5, y5, b5, r5, a5, i5, c5, t5, k5⟩ := mv_run xs q o a b i t e h hab hai hat hbi hbt hit d y3 y3a t3
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_, ?_, a5, ?_, ?_, t5, ?_⟩
    · rw [ar_a]
      have e1 : 6 * ones (incL (x i)) + 6 * lead (x i) = 6 * ones (x i) + 6 := by
        rw [← Nat.mul_add, ones_inc, Nat.mul_add]
      rw [a3] at b5
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right b3 3) b5) (Nat.le_of_eq ?_)
      exact ar_b _ _ d _ e1
    · exact iruns_seq xs q _ _ o o e x y3 y5
        (iruns_seq xs q _ _ o (o + 2 + 7) o x y3 y3
          (iruns_seq xs q _ _ o (o + 2) (o + 2 + 7) x x2 y3
            (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 r1 r2) r3) r4) r5
    · rw [i5, a3, binV_inc, Nat.add_assoc, Nat.add_comm 1 d]
    · rw [c5, y3b, trs_snoc]
    · intro r ra rb ri rt
      rw [k5 r ra rb ri rt, k3 r ri rt]
      show upd x1 b (true :: x1 b) r = x r
      rw [upd_other x1 b r _ rb]
      exact upd_other x a r _ ra

end Found.Pnp831

#print axioms Found.Pnp831.beq_symm
#print axioms Found.Pnp831.mv_run
