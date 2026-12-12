/-
  T330 piece 723. found/Pnp723 -- deterministic register machine time is closed under complement
  (route (a)-2, step (viii): the collapse at linear time needs co-nondeterministic = deterministic).

  negP D appends to D seven instructions at pc |D| that replace the first bit b of the output register
  16 by !b (an empty register 16, output false, gets [true]). The appended code takes three steps.
  So if D decides L within t |x| steps, negP D decides !L within t |x| + 3 steps (dt_compl): the run
  of D is a fragment run of negP D (Pnp68.frag_runs), the three last steps are computed directly, and
  the run stays on instructions throughout.
    * negB, negP; len_negP, frag_neg, step_neg, neg_tail, tail_inside, dt_compl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp720
import found.Pnp24

namespace Found.Pnp723

open Found.Pnp20 (Ins Cfg run step exec upd nthI run_add)
open Found.Pnp21 (Runs Frag runs_seq)
open Found.Pnp23 (appI nthI_app_r nthI_app_l)
open Found.Pnp68 (Inside frag_run frag_runs)
open Found.Pnp59 (inpR frag_self)
open Found.Owf4 (outBit)
open Found.Pnp720 (DecT)

/-- Flip the first bit of register 16; code placed at pc o. -/
def negB (o : Nat) : List Ins :=
  [.pop 16 (o + 1) (o + 3) (o + 5), .push 16 true, .jmp (o + 7), .push 16 true, .jmp (o + 7),
    .push 16 false, .jmp (o + 7)]

def negP (D : List Ins) : List Ins := appI D (negB D.length)

theorem len_negP (D : List Ins) : (negP D).length = D.length + 7 := Found.Pnp24.len_appI D _

theorem frag_neg (D : List Ins) : Frag (negP D) 0 D :=
  fun i ins h => nthI_app_l D _ (0 + i) (Found.Pnp21.shift 0 ins) (frag_self D i ins h)

theorem step_neg (D : List Ins) (i : Nat) (r : Nat -> List Bool) :
    step (negP D) (Cfg.mk (D.length + i) r) = exec (Cfg.mk (D.length + i) r) (nthI (negB D.length) i) := by
  show exec _ (nthI (appI D (negB D.length)) (D.length + i)) = _
  rw [nthI_app_r]

/-- The three appended steps flip the output bit. -/
theorem neg_tail (D : List Ins) (y : Nat -> List Bool) :
    (run (negP D) 3 (Cfg.mk (D.length + 0) y)).pc = D.length + 7 /\
    outBit ((run (negP D) 3 (Cfg.mk (D.length + 0) y)).regs 16) = !(outBit (y 16)) := by
  have e1 : run (negP D) 3 (Cfg.mk (D.length + 0) y) =
      run (negP D) 2 (Found.Pnp20.popTo (Cfg.mk (D.length + 0) y) 16 (D.length + 1) (D.length + 3) (D.length + 5) (y 16)) := by
    show run (negP D) 2 (step (negP D) (Cfg.mk (D.length + 0) y)) = _
    rw [step_neg]
    rfl
  rw [e1]
  cases e : y 16 with
  | nil =>
    show (run (negP D) 2 (Cfg.mk (D.length + 1) y)).pc = _ /\ outBit ((run (negP D) 2 (Cfg.mk (D.length + 1) y)).regs 16) = _
    have e2 : run (negP D) 2 (Cfg.mk (D.length + 1) y) = run (negP D) 1 (Cfg.mk (D.length + 1 + 1) (upd y 16 (true :: y 16))) := by
      show run (negP D) 1 (step (negP D) (Cfg.mk (D.length + 1) y)) = _
      rw [step_neg]; rfl
    rw [e2]
    show (step (negP D) (Cfg.mk (D.length + 2) (upd y 16 (true :: y 16)))).pc = _ /\
      outBit ((step (negP D) (Cfg.mk (D.length + 2) (upd y 16 (true :: y 16)))).regs 16) = _
    rw [step_neg]
    exact ⟨rfl, by show outBit (upd y 16 (true :: y 16) 16) = !(outBit []); rfl⟩
  | cons b t =>
    cases b with
    | false =>
      show (run (negP D) 2 (Cfg.mk (D.length + 3) (upd y 16 t))).pc = _ /\
        outBit ((run (negP D) 2 (Cfg.mk (D.length + 3) (upd y 16 t))).regs 16) = _
      have e2 : run (negP D) 2 (Cfg.mk (D.length + 3) (upd y 16 t)) =
          run (negP D) 1 (Cfg.mk (D.length + 3 + 1) (upd (upd y 16 t) 16 (true :: upd y 16 t 16))) := by
        show run (negP D) 1 (step (negP D) (Cfg.mk (D.length + 3) (upd y 16 t))) = _
        rw [step_neg]; rfl
      rw [e2]
      show (step (negP D) (Cfg.mk (D.length + 4) _)).pc = _ /\ outBit ((step (negP D) (Cfg.mk (D.length + 4) _)).regs 16) = _
      rw [step_neg]
      exact ⟨rfl, rfl⟩
    | true =>
      show (run (negP D) 2 (Cfg.mk (D.length + 5) (upd y 16 t))).pc = _ /\
        outBit ((run (negP D) 2 (Cfg.mk (D.length + 5) (upd y 16 t))).regs 16) = _
      have e2 : run (negP D) 2 (Cfg.mk (D.length + 5) (upd y 16 t)) =
          run (negP D) 1 (Cfg.mk (D.length + 5 + 1) (upd (upd y 16 t) 16 (false :: upd y 16 t 16))) := by
        show run (negP D) 1 (step (negP D) (Cfg.mk (D.length + 5) (upd y 16 t))) = _
        rw [step_neg]; rfl
      rw [e2]
      show (step (negP D) (Cfg.mk (D.length + 6) _)).pc = _ /\ outBit ((step (negP D) (Cfg.mk (D.length + 6) _)).regs 16) = _
      rw [step_neg]
      exact ⟨rfl, rfl⟩


/-- The appended steps stay on instructions. -/
theorem tail_inside (D : List Ins) (y : Nat -> List Bool) : forall i, i < 3 ->
    Exists fun ins => nthI (negP D) (run (negP D) i (Cfg.mk (D.length + 0) y)).pc = some ins := by
  have hn : forall j, j < 7 -> Exists fun ins => nthI (negP D) (D.length + j) = some ins := by
    intro j hj
    show Exists fun ins => nthI (appI D (negB D.length)) (D.length + j) = some ins
    rw [nthI_app_r]
    cases j with
    | zero => exact ⟨_, rfl⟩
    | succ j => cases j with
      | zero => exact ⟨_, rfl⟩
      | succ j => cases j with
        | zero => exact ⟨_, rfl⟩
        | succ j => cases j with
          | zero => exact ⟨_, rfl⟩
          | succ j => cases j with
            | zero => exact ⟨_, rfl⟩
            | succ j => cases j with
              | zero => exact ⟨_, rfl⟩
              | succ j => cases j with
                | zero => exact ⟨_, rfl⟩
                | succ j => exact absurd hj (Nat.not_lt_of_le (Nat.le_add_left 7 j))
  intro i hi
  cases i with
  | zero => exact hn 0 (Nat.succ_pos 6)
  | succ i =>
    have e1 : run (negP D) (i + 1) (Cfg.mk (D.length + 0) y) =
        run (negP D) i (Found.Pnp20.popTo (Cfg.mk (D.length + 0) y) 16 (D.length + 1) (D.length + 3) (D.length + 5) (y 16)) := by
      show run (negP D) i (step (negP D) (Cfg.mk (D.length + 0) y)) = _
      rw [step_neg]
      rfl
    rw [e1]
    cases i with
    | zero =>
      cases y 16 with
      | nil => exact hn 1 (Nat.le_of_ble_eq_true rfl)
      | cons b t => cases b with
        | false => exact hn 3 (Nat.le_of_ble_eq_true rfl)
        | true => exact hn 5 (Nat.le_of_ble_eq_true rfl)
    | succ i =>
      cases i with
      | succ i => exact absurd hi (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))))
      | zero =>
        cases y 16 with
        | nil =>
          show Exists fun ins => nthI (negP D) (step (negP D) (Cfg.mk (D.length + 1) _)).pc = some ins
          rw [step_neg]; exact hn 2 (Nat.le_of_ble_eq_true rfl)
        | cons b t => cases b with
          | false =>
            show Exists fun ins => nthI (negP D) (step (negP D) (Cfg.mk (D.length + 3) _)).pc = some ins
            rw [step_neg]; exact hn 4 (Nat.le_of_ble_eq_true rfl)
          | true =>
            show Exists fun ins => nthI (negP D) (step (negP D) (Cfg.mk (D.length + 5) _)).pc = some ins
            rw [step_neg]; exact hn 6 (Nat.le_of_ble_eq_true rfl)

/-- Deterministic time t is closed under complement, at the cost of three steps. -/
theorem dt_compl (D : List Ins) (t : Nat -> Nat) (L : List Bool -> Bool) (hd : DecT D t L) :
    DecT (negP D) (fun n => t n + 3) (fun x => !(L x)) := fun x => by
  obtain ⟨N, y, hN, hr, hin, hout⟩ := hd x
  have r1 : Runs (negP D) N 0 (inpR x) (0 + D.length) y := frag_runs (negP D) 0 D (frag_neg D) N _ y hr hin
  rw [Nat.zero_add, <- Nat.add_zero D.length] at r1
  have nt := neg_tail D y
  have r2 : Runs (negP D) 3 (D.length + 0) y (D.length + 7) (run (negP D) 3 (Cfg.mk (D.length + 0) y)).regs :=
    ⟨nt.1, fun _ => rfl⟩
  have r := runs_seq (negP D) N 3 0 (D.length + 0) (D.length + 7) _ _ _ r1 r2
  refine ⟨N + 3, (run (negP D) 3 (Cfg.mk (D.length + 0) y)).regs, Nat.add_le_add_right hN 3, ?_, ?_, ?_⟩
  · rw [len_negP]; exact r
  · intro m hm
    cases Nat.lt_or_ge m N with
    | inl hl =>
      obtain ⟨ins, hi⟩ := hin m hl
      have fr := frag_run (negP D) 0 D (frag_neg D) m 0 (inpR x) (fun m' hm' => hin m' (Nat.lt_trans hm' hl))
      refine ⟨Found.Pnp21.shift 0 ins, ?_⟩
      show nthI (negP D) (run (negP D) m (Cfg.mk (0 + 0) (inpR x))).pc = _
      rw [fr.1]
      exact frag_neg D _ ins hi
    | inr hg =>
      obtain ⟨i, hi⟩ := Found.Pnp58.le_ex N m hg
      have hi3 : i < 3 := Nat.lt_of_add_lt_add_left (by rw [<- hi]; exact hm)
      have ev := Found.Pnp20.run_eqv (negP D) i _ _ (show Found.Pnp20.Eqv (run (negP D) N (Cfg.mk 0 (inpR x))) (Cfg.mk (D.length + 0) y) from ⟨r1.1, r1.2⟩)
      obtain ⟨ins, h3⟩ := tail_inside D y i hi3
      refine ⟨ins, ?_⟩
      rw [hi, run_add, ev.1]
      exact h3
  · show _ = !(L x)
    rw [<- hout]
    exact nt.2

end Found.Pnp723

#print axioms Found.Pnp723.len_negP
#print axioms Found.Pnp723.frag_neg
#print axioms Found.Pnp723.step_neg
#print axioms Found.Pnp723.neg_tail
#print axioms Found.Pnp723.tail_inside
#print axioms Found.Pnp723.dt_compl
