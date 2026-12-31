/-
  T330 piece 3474. found/Pnp3474 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2e-2): the head block puts the
  point length into the state and mark registers.
  After the first head block (Pnp3471) register 12 holds n ones. set_run: dupP 12 1 8 9 appends a copy of register 12 to
  the state register 1 and mvallP 12 10 moves register 12 onto the mark register 10 (n ones reversed are n ones,
  Pnp3467 revApp_rep), so both registers 1 and 10 hold n ones and register 12 is empty. head2_run joins both blocks:
  from inpR T the head ends with register 7 = T, registers 1 and 10 = n ones (n = lgF |T| |T|) and every other
  register empty (beq_cases sorts the registers that the blocks touch). The two calls that turn registers 1 and 10
  into the start state and the round marks follow (call_at, Pnp3403).
    * beq_cases, set_run, h2Out, head2_run.
  CIC dependence: none.
-/
import found.Pnp3471
namespace Found.Pnp3474
set_option autoImplicit false
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp2290 (lgF)
open Found.Pnp2343 (mvallP mvall_run)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2360 (dupP dup_run app_nil2)
open Found.Pnp3467 (lgP revApp_rep len_rep)
open Found.Pnp3471 (hdOut head_run)
open Found.Pnp59 (inpR inpR_13 inpR_other)

theorem beq_cases (i r : Nat) (P : Nat -> Prop) (ht : P r) (hf : Nat.beq i r = false -> P i) : P i := by
  cases h : Nat.beq i r with
  | true => rw [Nat.eq_of_beq_eq_true h]; exact ht
  | false => exact hf h

/-- **copy n ones from register 12 into registers 1 and 10.** -/
theorem set_run (prog : List Ins) (o : Nat) (hf1 : Frag prog o (dupP 12 1 8 9)) (hf2 : Frag prog (o + 17) (mvallP 12 10))
    (m : Nat) (x : Nat -> List Bool) (h12 : x 12 = List.replicate m true) (h1 : x 1 = []) (h10 : x 10 = [])
    (h8 : x 8 = []) (h9 : x 9 = []) :
    Exists fun y : Nat -> List Bool => Runs prog (10 * m + 3 + (3 * m + 1)) o x (o + 17 + 5) y /\
      y 1 = List.replicate m true /\ y 10 = List.replicate m true /\ y 12 = [] /\ y 8 = [] /\ y 9 = [] /\
      (forall i, memN i [12, 1, 8, 9, 10] = false -> y i = x i) := by
  cases dup_run prog o 12 1 8 9 hf1 rfl rfl rfl rfl rfl rfl x h8 h9 with
  | intro y1 hy1 =>
    have e12 : y1 12 = List.replicate m true := hy1.2.1.trans h12
    have e10 : y1 10 = [] := (hy1.2.2.2.2.2 10 rfl).trans h10
    cases mvall_run prog (o + 17) 12 10 hf2 rfl (List.replicate m true) [] y1 e12 e10 with
    | intro y hy =>
      have hl : (x 12).length = m := by rw [h12]; exact len_rep m
      have hR := runs_seq prog _ _ _ _ _ _ _ _ hy1.1 hy.1
      rw [hl, len_rep] at hR
      refine ⟨y, hR, ?_, ?_, hy.2.1, ?_, ?_, ?_⟩
      · rw [hy.2.2.2 1 rfl rfl, hy1.2.2.1, h12, h1]; exact app_nil2 _
      · rw [hy.2.2.1, revApp_rep]; exact app_nil2 _
      · rw [hy.2.2.2 8 rfl rfl]; exact hy1.2.2.2.1
      · rw [hy.2.2.2 9 rfl rfl]; exact hy1.2.2.2.2.1
      · intro i hi
        have m1 := memN_false i 12 _ hi
        have m2 := memN_false i 1 _ m1.2
        have m3 := memN_false i 8 _ m2.2
        have m4 := memN_false i 9 _ m3.2
        have m5 := memN_false i 10 _ m4.2
        have hm : memN i [12, 1, 8, 9] = false := by
          show (Nat.beq i 12 || (Nat.beq i 1 || (Nat.beq i 8 || (Nat.beq i 9 || false)))) = false
          rw [m1.1, m2.1, m3.1, m4.1]; rfl
        rw [hy.2.2.2 i m1.1 m5.1]
        exact hy1.2.2.2.2.2 i hm

/-- the end state of the whole head block. -/
def h2Out (prog : List Ins) (o : Nat) (T : List Bool) : Prop :=
  Exists fun N => Exists fun y : Nat -> List Bool =>
    N <= 10 * T.length + 3 + (lgF T.length T.length + 1) * (5 * T.length + 12) +
      (10 * lgF T.length T.length + 3 + (3 * lgF T.length T.length + 1)) /\
    Runs prog N o (inpR T) (o + 17 + 13 + 17 + 5) y /\ y 7 = T /\ y 1 = List.replicate (lgF T.length T.length) true /\
    y 10 = List.replicate (lgF T.length T.length) true /\
    (forall i, Nat.beq i 7 = false -> Nat.beq i 1 = false -> Nat.beq i 10 = false -> y i = [])

/-- **the whole head block: table to register 7, n ones to registers 1 and 10, the rest empty.** -/
theorem head2_run (prog : List Ins) (o : Nat) (hf1 : Frag prog o (dupP 13 7 8 9))
    (hf2 : Frag prog (o + 17) (lgP 13 12 2)) (hf3 : Frag prog (o + 17 + 13) (dupP 12 1 8 9))
    (hf4 : Frag prog (o + 17 + 13 + 17) (mvallP 12 10)) (T : List Bool) : h2Out prog o T := by
  match head_run prog o hf1 hf2 T with
  | ⟨N, y1, hN, hR, a7, a12, a13, a2, a8, a9, ao⟩ =>
    have a1 : y1 1 = [] := (ao 1 rfl).trans (inpR_other T 1 rfl)
    have a10 : y1 10 = [] := (ao 10 rfl).trans (inpR_other T 10 rfl)
    match set_run prog (o + 17 + 13) hf3 hf4 (lgF T.length T.length) y1 a12 a1 a10 a8 a9 with
    | ⟨y, hR2, b1, b10, b12, b8, b9, bo⟩ =>
      refine ⟨N + (10 * lgF T.length T.length + 3 + (3 * lgF T.length T.length + 1)), y,
        Nat.add_le_add_right hN _, runs_seq prog _ _ _ _ _ _ _ _ hR hR2, ?_, b1, b10, ?_⟩
      · rw [bo 7 rfl]; exact a7
      · intro i h7 h1 h10
        refine beq_cases i 12 (fun j => y j = []) b12 (fun h12 => ?_)
        refine beq_cases i 8 (fun j => y j = []) b8 (fun h8 => ?_)
        refine beq_cases i 9 (fun j => y j = []) b9 (fun h9 => ?_)
        have hm : memN i [12, 1, 8, 9, 10] = false := by
          show (Nat.beq i 12 || (Nat.beq i 1 || (Nat.beq i 8 || (Nat.beq i 9 || (Nat.beq i 10 || false))))) = false
          rw [h12, h1, h8, h9, h10]; rfl
        rw [bo i hm]
        refine beq_cases i 13 (fun j => y1 j = []) a13 (fun h13 => ?_)
        refine beq_cases i 2 (fun j => y1 j = []) a2 (fun h2 => ?_)
        have hm2 : memN i [13, 7, 8, 9, 12, 2] = false := by
          show (Nat.beq i 13 || (Nat.beq i 7 || (Nat.beq i 8 || (Nat.beq i 9 || (Nat.beq i 12 || (Nat.beq i 2 || false)))))) = false
          rw [h13, h7, h8, h9, h12, h2]; rfl
        rw [ao i hm2]
        exact inpR_other T i h13

end Found.Pnp3474

#print axioms Found.Pnp3474.beq_cases
#print axioms Found.Pnp3474.set_run
#print axioms Found.Pnp3474.head2_run
