/-
  T330 piece 3471. found/Pnp3471 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2e-1): the first head block.
  The decider starts from inpR T (the table T in register 13, every other register empty, Pnp59). The head block
  hdP = dupP 13 7 8 9 followed by lgP 13 12 2 first copies T into the source register 7 (Pnp2360 dup_run) and then
  turns register 13 into the point length n = lgF |T| |T| in unary in register 12 (Pnp3467 lg_run). head_run: the run
  takes at most 10 |T| + 3 + (lgF |T| |T| + 1) (5 |T| + 12) steps and ends with register 7 = T, register 12 = n ones,
  registers 13, 2, 8, 9 empty and every other register as in inpR T.
    * hdOut, head_run.
  CIC dependence: none.
-/
import found.Pnp3467
import found.Pnp59
namespace Found.Pnp3471
set_option autoImplicit false
open Found.Pnp20 (Ins)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp2290 (lgF)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2360 (dupP dup_run app_nil2)
open Found.Pnp3467 (lgP lg_run)
open Found.Pnp59 (inpR inpR_13 inpR_other)

/-- the end state of the first head block. -/
def hdOut (prog : List Ins) (o : Nat) (T : List Bool) : Prop :=
  Exists fun N => Exists fun y : Nat -> List Bool =>
    N <= 10 * T.length + 3 + (lgF T.length T.length + 1) * (5 * T.length + 12) /\
    Runs prog N o (inpR T) (o + 17 + 13) y /\ y 7 = T /\ y 12 = List.replicate (lgF T.length T.length) true /\
    y 13 = [] /\ y 2 = [] /\ y 8 = [] /\ y 9 = [] /\
    (forall i, memN i [13, 7, 8, 9, 12, 2] = false -> y i = inpR T i)

/-- **the first head block: copy the table to register 7 and its point length to register 12.** -/
theorem head_run (prog : List Ins) (o : Nat) (hf1 : Frag prog o (dupP 13 7 8 9))
    (hf2 : Frag prog (o + 17) (lgP 13 12 2)) (T : List Bool) : hdOut prog o T := by
  have h8 : inpR T 8 = [] := inpR_other T 8 rfl
  have h9 : inpR T 9 = [] := inpR_other T 9 rfl
  cases dup_run prog o 13 7 8 9 hf1 rfl rfl rfl rfl rfl rfl (inpR T) h8 h9 with
  | intro y1 hy1 =>
    have e13 : y1 13 = T := hy1.2.1.trans (inpR_13 T)
    have e12 : y1 12 = [] := (hy1.2.2.2.2.2 12 rfl).trans (inpR_other T 12 rfl)
    have e2 : y1 2 = [] := (hy1.2.2.2.2.2 2 rfl).trans (inpR_other T 2 rfl)
    match lg_run prog (o + 17) 13 12 2 hf2 rfl rfl rfl T.length T [] y1 e13 e12 e2 (Nat.le_refl _) with
    | ⟨N, y, hN, hR, yA, yT, yD, yo⟩ =>
      have hl : (inpR T 13).length = T.length := congrArg List.length (inpR_13 T)
      refine ⟨10 * (inpR T 13).length + 3 + N, y, ?_, runs_seq prog _ _ _ _ _ _ _ _ hy1.1 hR, ?_, ?_, yA, yT, ?_, ?_, ?_⟩
      · rw [hl]; exact Nat.add_le_add_left hN _
      · rw [yo 7 rfl rfl rfl, hy1.2.2.1, inpR_13, inpR_other T 7 rfl]; exact app_nil2 T
      · rw [yD]; exact app_nil2 _
      · rw [yo 8 rfl rfl rfl]; exact hy1.2.2.2.1
      · rw [yo 9 rfl rfl rfl]; exact hy1.2.2.2.2.1
      · intro i hi
        have m1 := memN_false i 13 _ hi
        have m2 := memN_false i 7 _ m1.2
        have m3 := memN_false i 8 _ m2.2
        have m4 := memN_false i 9 _ m3.2
        have m5 := memN_false i 12 _ m4.2
        have m6 := memN_false i 2 _ m5.2
        have hm : memN i [13, 7, 8, 9] = false := by
          show (Nat.beq i 13 || (Nat.beq i 7 || (Nat.beq i 8 || (Nat.beq i 9 || false)))) = false
          rw [m1.1, m2.1, m3.1, m4.1]; rfl
        rw [yo i m1.1 m5.1 m6.1]
        exact hy1.2.2.2.2.2 i hm

end Found.Pnp3471

#print axioms Found.Pnp3471.head_run
