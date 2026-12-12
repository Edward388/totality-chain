/-
  T330 piece 276. found/Pnp276 -- the doubling program at any offset of a larger program (route W,
  step W4a).

  Pnp274 runs dbl c a s as a whole program from pc 0. Here prog is any program that contains dbl at
  offset o (Pnp21.Frag prog o (dbl c a s)); the same register functions (Pnp274.fin, fo, nbo) give
  the run from pc o to the exit o + 11, with the same step count (Pnp275.dbl_steps applies).
    * in_bodyO, in_runO, mv_fragO, mv_runO, out_bodyO, dbl_runO.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp275

namespace Found.Pnp276

open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg run step exec upd selR nthI move upd_same upd_other beq_refl')
open Found.Pnp21 (Frag Runs runs_seq frag_move_run shift)
open Found.Pnp22 (steps iter loop_run)
open Found.Pnp23 (tr)
open Found.Pnp274 (dbl fin fo nbo mvR in_iter out_iter fo_other)

section
variable (c a s : Nat) (prog : List Ins) (o : Nat) (hf : Frag prog o (dbl c a s))

include hf in
theorem in_bodyO (x : Nat -> List Bool) : Runs prog 2 (o + 1 + 1) x (o + 1 + 1 + 2) (fin s x) := by
  have h2 : nthI prog (o + 1 + 1) = some (.push s true) := hf 2 _ rfl
  have h3 : nthI prog (o + 1 + 1 + 1) = some (.push s true) := hf 3 _ rfl
  have e1 : step prog (Cfg.mk (o + 1 + 1) x) = Cfg.mk (o + 1 + 1 + 1) (upd x s (true :: x s)) := by
    show exec _ (nthI prog (o + 1 + 1)) = _
    rw [h2]
    rfl
  have e2 : step prog (Cfg.mk (o + 1 + 1 + 1) (upd x s (true :: x s))) =
      Cfg.mk (o + 1 + 1 + 1 + 1) (upd (upd x s (true :: x s)) s (true :: upd x s (true :: x s) s)) := by
    show exec _ (nthI prog (o + 1 + 1 + 1)) = _
    rw [h3]
    rfl
  show (run prog 0 (step prog (step prog (Cfg.mk (o + 1 + 1) x)))).pc = o + 1 + 1 + 2 /\
    forall i, (run prog 0 (step prog (step prog (Cfg.mk (o + 1 + 1) x)))).regs i = fin s x i
  rw [e1, e2]
  refine And.intro rfl (fun i => ?_)
  show selR (Nat.beq i s) (true :: selR (Nat.beq s s) (true :: x s) (x s)) (selR (Nat.beq i s) (true :: x s) (x i)) =
    selR (Nat.beq i s) (true :: true :: x s) (x i)
  rw [beq_refl']
  cases Nat.beq i s <;> rfl

include hf in
theorem in_runO (has : Nat.beq a s = false) (x : Nat -> List Bool) :
    Runs prog (steps a (fun _ => 2) (fin s) (x a) x) (o + 1) x (o + 5) (iter a (fin s) (x a) x) :=
  loop_run a (fun _ => 2) (fin s) prog (o + 1) 2 (o + 5) (hf 1 _ rfl) (hf 4 _ rfl)
    (fun y => in_bodyO c a s prog o hf y) (fun y => upd_other y s a _ has) (x a) x rfl

include hf in
theorem mv_fragO : Frag prog (o + 5) (move s a) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; exact hf 5 _ rfl
  | 1, h => by cases h; exact hf 6 _ rfl
  | 2, h => by cases h; exact hf 7 _ rfl
  | 3, h => by cases h; exact hf 8 _ rfl
  | 4, h => by cases h; exact hf 9 _ rfl
  | _ + 5, h => by cases h

include hf in
theorem mv_runO (hsa : Nat.beq s a = false) (y : Nat -> List Bool) :
    Runs prog (3 * (y s).length + 1) (o + 5) y (o + 1 + 9) (mvR a s y) := by
  have mv := frag_move_run prog (o + 5) s a (mv_fragO c a s prog o hf) hsa (y s) (y a) y rfl rfl
  refine And.intro mv.1 (fun i => ?_)
  show _ = selR (Nat.beq i s) [] (selR (Nat.beq i a) (Found.Pnp20.revApp (y s) (y a)) (y i))
  cases hi : Nat.beq i s with
  | true =>
    rw [Found.Pnp2.beq_eq i s hi]
    exact mv.2.1
  | false =>
    cases hj : Nat.beq i a with
    | true =>
      rw [Found.Pnp2.beq_eq i a hj]
      exact mv.2.2.1
    | false => exact mv.2.2.2 i hi hj

include hf in
theorem out_bodyO (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (x : Nat -> List Bool) :
    Runs prog (nbo a s x) (o + 1) x (o + 1 + 9) (fo a s x) :=
  runs_seq prog _ _ (o + 1) (o + 5) (o + 1 + 9) x _ _ (in_runO c a s prog o hf has x) (mv_runO c a s prog o hf hsa _)

include hf in
/-- The doubling program at offset o: from c = l, a = 1^m, s = [] it reaches o + 11 with a = 1^(2^|l| m). -/
theorem dbl_runO (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (hac : Nat.beq a c = false)
    (hsc : Nat.beq s c = false) (hca : Nat.beq c a = false) (hcs : Nat.beq c s = false)
    (l : List Bool) (x : Nat -> List Bool) (m : Nat) (hc : x c = l) (ha : x a = tr m) (hs : x s = []) :
    Runs prog (steps c (nbo a s) (fo a s) l x) o x (o + 11) (iter c (fo a s) l x) /\
      iter c (fo a s) l x a = tr (pow2 l.length * m) /\ iter c (fo a s) l x s = [] /\
      (forall i, Nat.beq i c = false -> Nat.beq i a = false -> Nat.beq i s = false -> iter c (fo a s) l x i = x i) := by
  have R := loop_run c (nbo a s) (fo a s) prog o 9 (o + 11) (hf 0 _ rfl) (hf 10 _ rfl)
    (fun y => out_bodyO c a s prog o hf has hsa y) (fun y => fo_other a s has hsa y c hca hcs) l x hc
  have ⟨A, S, O⟩ := out_iter c a s has hsa hac hsc l x m ha hs
  rw [Found.Pnp274.dN_val] at A
  exact And.intro R (And.intro A (And.intro S O))

end

end Found.Pnp276

#print axioms Found.Pnp276.in_bodyO
#print axioms Found.Pnp276.in_runO
#print axioms Found.Pnp276.mv_fragO
#print axioms Found.Pnp276.mv_runO
#print axioms Found.Pnp276.out_bodyO
#print axioms Found.Pnp276.dbl_runO
