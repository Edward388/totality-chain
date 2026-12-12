/-
  T330 piece 291. found/Pnp291 -- closed decision programs with a looping tail (route W,
  step W4c (2)).

  A decision program D of a language L within time T (Pnp280.DecT) stays a decision program of L
  within T after clamping its targets at |D| (decT_clamp). Appending the tail
  pop 16 (n+1) (n+1) (n+2); jmp (n+1); jmp (n+2) (n = |D|) to a program whose targets are at most
  n gives a closed program (closed_tail, Pnp290.Closed) that reaches pc n + 1 + bN (L x) within
  T |x| + 1 steps (pt_runs).
    * PT, decT_clamp, nthI_split, lt13, lt23, tail_tl, closed_tail, pt_runs, closed_pt_clamp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp290

namespace Found.Pnp291

open Found.Pnp20 (Ins Cfg nthI step run popTo exec)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp59 (inpR)
open Found.Owf4 (outBit)
open Found.Pnp280 (DecT)
open Found.Pnp286 (bN tailI tailL frag_pre nthI_end len_app3 pop_pc)
open Found.Pnp289 (clampP TgtLe tgt_clamp clamp_runs clamp_inside len_map nthI_lt)
open Found.Pnp290 (TL Closed)

/-- The program with the looping tail. -/
def PT (D : List Ins) : List Ins := D ++ tailL D.length

theorem decT_clamp (D : List Ins) (T : Nat -> Nat) (L : List Bool -> Bool) (h : DecT D T L) :
    DecT (clampP D.length D) T L := by
  intro x
  have ⟨N, y, hN, hr, hin, hout⟩ := h x
  exact Exists.intro N (Exists.intro y (And.intro hN (And.intro (clamp_runs D N _ y hr hin)
    (And.intro (clamp_inside D N _ y hr hin) hout))))

theorem nthI_split (B : List Ins) (ins : Ins) : forall (A : List Ins) (i : Nat), nthI (A ++ B) i = some ins ->
    nthI A i = some ins \/ Exists fun j => i = A.length + j /\ nthI B j = some ins
  | [], i, h => Or.inr (Exists.intro i (And.intro (Nat.zero_add i).symm h))
  | _ :: _, 0, h => Or.inl h
  | _ :: A, i + 1, h => by
    cases nthI_split B ins A i h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      have ⟨j, ej, hj⟩ := h2
      refine Or.inr (Exists.intro j (And.intro ?_ hj))
      rw [ej]
      exact Nat.add_right_comm A.length j 1

theorem lt13 (n : Nat) : n + 1 < n + 3 := Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) n
theorem lt23 (n : Nat) : n + 2 < n + 3 := Nat.add_lt_add_left (Nat.lt_succ_self 2) n

theorem tail_tl (n : Nat) : forall (j : Nat) (ins : Ins), nthI (tailL n) j = some ins -> TL (n + 3) (n + j) ins
  | 0, ins, h => by
    cases h
    exact And.intro (lt13 n) (And.intro (lt13 n) (lt23 n))
  | 1, ins, h => by
    cases h
    exact lt13 n
  | 2, ins, h => by
    cases h
    exact lt23 n
  | _ + 3, _, h => nomatch h

theorem closed_tail (D : List Ins) (hD : forall i ins, nthI D i = some ins -> TgtLe D.length ins) :
    Closed (PT D) := by
  intro i ins h
  have hl : (PT D).length = D.length + 3 := len_app3 _ _ _ D
  rw [hl]
  cases nthI_split (tailL D.length) ins D i h with
  | inl h1 =>
    have hi : i < D.length := nthI_lt D i ins h1
    have ht := hD i ins h1
    have big : D.length < D.length + 3 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 2)
    cases ins with
    | push r b => exact Nat.lt_of_le_of_lt hi big
    | pop r e z o => exact And.intro (Nat.lt_of_le_of_lt ht.1 big) (And.intro (Nat.lt_of_le_of_lt ht.2.1 big)
        (Nat.lt_of_le_of_lt ht.2.2 big))
    | jmp l => exact Nat.lt_of_le_of_lt ht big
  | inr h2 =>
    have ⟨j, ej, hj⟩ := h2
    rw [ej]
    exact tail_tl D.length j ins hj

theorem pt_runs (D : List Ins) (T : Nat -> Nat) (L : List Bool -> Bool) (h : DecT D T L) (x : List Bool) :
    Exists fun N => Exists fun y => N <= T x.length + 1 /\
      Runs (PT D) N 0 (inpR x) (D.length + 1 + bN (L x)) y := by
  have ⟨N, y, hN, hr, hin, hout⟩ := h x
  have fr := Found.Pnp68.frag_runs (PT D) 0 D (frag_pre _ _) N (inpR x) y hr hin
  rw [Nat.zero_add] at fr
  have h1 : Runs (PT D) 1 D.length y (D.length + 1 + bN (L x)) (run (PT D) 1 (Cfg.mk D.length y)).regs := by
    refine And.intro ?_ (fun _ => rfl)
    show (exec (Cfg.mk D.length y) (nthI (D ++ tailI D.length :: _) D.length)).pc = _
    rw [nthI_end]
    show (popTo (Cfg.mk D.length y) 16 (D.length + 1) (D.length + 1) (D.length + 2) (y 16)).pc = _
    rw [pop_pc, hout]
  exact Exists.intro (N + 1) (Exists.intro _ (And.intro (Nat.succ_le_succ hN)
    (runs_seq (PT D) N 1 0 _ _ (inpR x) y _ fr h1)))

/-- The clamped program with its tail is closed. -/
theorem closed_pt_clamp (D : List Ins) : Closed (PT (clampP D.length D)) := by
  apply closed_tail
  intro i ins hi
  have e : (clampP D.length D).length = D.length := len_map _ D
  rw [e]
  exact tgt_clamp D.length D i ins hi

end Found.Pnp291

#print axioms Found.Pnp291.decT_clamp
#print axioms Found.Pnp291.nthI_split
#print axioms Found.Pnp291.lt13
#print axioms Found.Pnp291.lt23
#print axioms Found.Pnp291.tail_tl
#print axioms Found.Pnp291.closed_tail
#print axioms Found.Pnp291.pt_runs
#print axioms Found.Pnp291.closed_pt_clamp
