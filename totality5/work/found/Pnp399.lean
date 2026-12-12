/-
  T330 piece 399. found/Pnp399 -- P_RM is contained in P_TM and NP_RM in NP_TM (direction RM -> TM of P_RM = P_TM).

  A register program D deciding L within the polynomial e (Owf4.DecRM) is decided by the
  multi-tape Turing machine rmTM D R (R = rB D + 17, above every register D uses) within
  2 n + 4 + 2 e(n) Turing steps: the input copy (Pnp396, 2 |x| + 2 steps), the run (Pnp398, at most
  2 N steps for N <= e(|x|) register steps), and the end stage (Pnp397, 2 steps).
    * nthI_len, rB, rB_ok, two_mul', step_bound, eB, dec_rm_tm, p_rm_tm, np_rm_tm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp398
import found.Owf4

namespace Found.Pnp399

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg nthI run)
open Found.Pnp386 (MC stepM runM initM run_add DecTM InPtm)
open Found.Pnp390 (rmTM)
open Found.Pnp392 (Sim)
open Found.Pnp396 (copy_sim)
open Found.Pnp397 (end_sim c_end)
open Found.Pnp398 (insReg RegOK sim_eqv sim_run)
open Found.Owf4 (outBit DecRM InPrm)

theorem nthI_len : forall D : List Ins, nthI D D.length = none
  | [] => rfl
  | _ :: D => nthI_len D

/-- A bound above every register a program uses. -/
def rB : List Ins -> Nat
  | [] => 0
  | i :: D => insReg i + 1 + rB D

theorem rB_le : forall (D : List Ins) (pc : Nat) (ins : Ins), nthI D pc = some ins -> insReg ins + 1 <= rB D
  | [], _, _, h => nomatch h
  | i :: D, 0, ins, h => by
    cases h
    exact Nat.le_add_right _ _
  | i :: D, pc + 1, ins, h => Nat.le_trans (rB_le D pc ins h) (Nat.le_add_left _ _)

theorem rB_ok (D : List Ins) : RegOK D (rB D + 17) :=
  fun pc ins h => Nat.le_trans (rB_le D pc ins h) (Nat.le_add_right _ _)

theorem two_mul' : forall n : Nat, 2 * n = n + n
  | 0 => rfl
  | n + 1 => (congrArg (fun z => z + 2) (two_mul' n)).trans (Nat.succ_add n (n + 1)).symm

/-- The step count against the bound. -/
theorem step_bound (n t P : Nat) (ht : t <= P + P) : n + 1 + n + 1 + t + 2 <= n + n + 4 + (P + P) := by
  have e1 : n + 1 + n + 1 + 2 = n + n + 4 := congrArg (fun z => z + 3) (Nat.succ_add n n)
  have e2 : n + 1 + n + 1 + t + 2 = n + n + 4 + t :=
    (Nat.add_right_comm (n + 1 + n + 1) t 2).trans (congrArg (fun z => z + t) e1)
  exact Nat.le_trans (Nat.le_of_eq e2) (Nat.add_le_add_left ht (n + n + 4))

/-- The bound 2 n + 4 + 2 e(n). -/
def eB (e : PE) : PE := .add (.add (.add .x .x) (.c 4)) (.add e e)

/-- A register program deciding L in polynomial time gives a Turing machine deciding L. -/
theorem dec_rm_tm (D : List Ins) (R : Nat) (hok : RegOK D R) (hR : 17 <= R) (e : PE)
    (L : List Bool -> Bool) (h : DecRM D e L) : DecTM (rmTM D R) (eB e) L := by
  intro x
  have ⟨N, y, hN, hrun, hin, hout⟩ := h x
  have h14 : 14 <= R := Nat.le_trans (Nat.le_add_right 14 3) hR
  have s1 := copy_sim D R h14 x
  have ⟨t, ht, s2⟩ := sim_run D R hok N 0 (Found.Pnp59.inpR x) _ s1 hin
  have hpc : (run D N (Cfg.mk 0 (Found.Pnp59.inpR x))).pc = D.length := hrun.1
  rw [hpc] at s2
  have s3 := sim_eqv D R _ D.length _ y s2 hrun.2
  have ⟨hh, ha⟩ := end_sim D R hR _ D.length y (nthI_len D) (c_end D) s3
  have hT : 2 * N <= pe e x.length + pe e x.length := by
    rw [← two_mul']
    exact Nat.mul_le_mul_left 2 hN
  refine ⟨x.length + 1 + x.length + 1 + t + 2, ?_, ?_, ?_⟩
  · exact step_bound x.length t (pe e x.length) (Nat.le_trans ht hT)
  · show (rmTM D R).halt (stepM (rmTM D R) (stepM (rmTM D R)
      (runM (rmTM D R) (x.length + 1 + x.length + 1 + t) (initM (rmTM D R) x)))).q = true
    rw [run_add]
    exact hh
  · show (rmTM D R).acc (stepM (rmTM D R) (stepM (rmTM D R)
      (runM (rmTM D R) (x.length + 1 + x.length + 1 + t) (initM (rmTM D R) x)))).q = L x
    rw [run_add, ha]
    exact hout

/-- P_RM is contained in P_TM. -/
theorem p_rm_tm (L : List Bool -> Bool) (h : InPrm L) : InPtm L := by
  have ⟨D, e, hd⟩ := h
  exact ⟨rmTM D (rB D + 17), eB e, dec_rm_tm D (rB D + 17) (rB_ok D) (Nat.le_add_left 17 _) e L hd⟩

/-- NP_RM is contained in NP_TM (the same verifier, decided on the Turing machine). -/
theorem np_rm_tm (L : List Bool -> Bool) (h : Found.Owf4.InNPrm L) : Found.Pnp386.InNPtm L := by
  have ⟨V, b, hv, hl⟩ := h
  exact ⟨V, b, p_rm_tm V hv, hl⟩

end Found.Pnp399

#print axioms Found.Pnp399.nthI_len
#print axioms Found.Pnp399.rB_le
#print axioms Found.Pnp399.rB_ok
#print axioms Found.Pnp399.two_mul'
#print axioms Found.Pnp399.step_bound
#print axioms Found.Pnp399.dec_rm_tm
#print axioms Found.Pnp399.p_rm_tm
#print axioms Found.Pnp399.np_rm_tm
