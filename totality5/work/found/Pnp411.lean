/-
  T330 piece 411. found/Pnp411 -- P_TM is contained in P_RM, and P_RM = P_TM, NP_RM = NP_TM.

  A multi-tape machine M deciding L within the polynomial e (Pnp386.DecTM) gives the register
  program prog M of Pnp410 deciding L within eT M e (Owf4.DecRM): the input loops place x
  (Pnp409.place, at most 3 n + 2 + (w + 4) n + (m + 2) steps), the one-step tree runs the stack
  machine up to the first halting time N0 <= e(n) (Pnp410.first_halt, Pnp408.mach_run, at most
  Bd M * N0 steps), and the halting exit writes the acceptance bit on register 16 and stops at the
  end of the program (Pnp410.exit_run, m + 2 steps). With Pnp399 (RM -> TM) this gives
  P_RM = P_TM and NP_RM = NP_TM.
    * eT, dec_tm_rm, p_tm_rm, np_tm_rm, p_rm_eq_tm, np_rm_eq_tm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp410
import found.Pnp399

namespace Found.Pnp411

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Cfg)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp386 (MTM runM initM DecTM InPtm InNPtm)
open Found.Pnp401 (runS srun)
open Found.Pnp408 (inside_seq mach_run Bd)
open Found.Pnp409 (sc0 place enc0 srep0)
open Found.Pnp410 (Hq rt E0 prog prog_len sub_L1 sub_L2 sub_one first_halt exit_run)
open Found.Owf4 (DecRM InPrm InNPrm)

/-- The step bound: placing the input, Bd M steps per machine step, and the exit. -/
def eT (M : MTM) (e : PE) : PE :=
  .add (.add (.add (.add (.add (.mul (.c 3) .x) (.c 2)) (.mul (.c (1 + (M.w + 2) + 1)) .x)) (.c (1 + M.m + 1)))
    (.mul (.c (Bd M)) e)) (.c (2 + M.m))

/-- A multi-tape machine deciding L in polynomial time gives a register program deciding L. -/
theorem dec_tm_rm (M : MTM) (e : PE) (L : List Bool -> Bool) (h : DecTM M e L) : DecRM (prog M) (eT M e) L := by
  intro x
  have ⟨N, hN, hh, ha⟩ := h x
  have ⟨N0, hle, hh0, hpre, heq⟩ := first_halt M (initM M x) N hh
  have ⟨y1, n1, R1, I1, hn1, h18, hR, ho⟩ := place M (prog M) 0 6 (rt M) (sub_L1 M) (sub_L2 M) x
  have he := enc0 M x y1 h18 hR ho
  have hq : forall s, (runS M s (sc0 M x)).q = (runM M s (initM M x)).q :=
    fun s => (srun M (initM M x) (sc0 M x) (srep0 M x) s).1.symm
  have hh' : forall s, s < N0 -> M.halt (runS M s (sc0 M x)).q = false := by
    intro s hs
    rw [hq s]
    exact hpre s hs
  have ⟨y2, n2, E2, _, R2, I2, hn2⟩ := mach_run M (rt M) (Hq M (E0 M)) (prog M) (sub_one M) (sc0 M x) y1 N0 he hh'
  have hhN : M.halt (runS M N0 (sc0 M x)).q = true := by
    rw [hq N0]
    exact hh0
  have ⟨z, R3, I3, hz⟩ := exit_run M (prog M) (rt M) (E0 M) (sub_one M) _ y2 E2 hhN
  have Ra := runs_seq (prog M) n1 n2 0 (rt M) (rt M) (Found.Pnp59.inpR x) y1 y2 R1 R2
  have Rb := runs_seq (prog M) (n1 + n2) (2 + M.m) 0 (rt M) (E0 M) (Found.Pnp59.inpR x) y2 z Ra R3
  have Ia := inside_seq (prog M) n1 n2 (Cfg.mk 0 (Found.Pnp59.inpR x)) (rt M) y1 I1 R1 I2
  have Ib := inside_seq (prog M) (n1 + n2) (2 + M.m) (Cfg.mk 0 (Found.Pnp59.inpR x)) (rt M) y2 Ia Ra I3
  refine ⟨n1 + n2 + (2 + M.m), z, ?_, ?_, Ib, ?_⟩
  · exact Nat.add_le_add (Nat.add_le_add hn1 (Nat.le_trans hn2 (Nat.mul_le_mul_left (Bd M) (Nat.le_trans hle hN))))
      (Nat.le_refl (2 + M.m))
  · rw [prog_len]
    exact Rb
  · rw [hz, hq N0, ← heq]
    exact ha

/-- P_TM is contained in P_RM. -/
theorem p_tm_rm (L : List Bool -> Bool) (h : InPtm L) : InPrm L := by
  have ⟨M, e, hd⟩ := h
  exact ⟨prog M, eT M e, dec_tm_rm M e L hd⟩

/-- NP_TM is contained in NP_RM (the same verifier, decided by the register program). -/
theorem np_tm_rm (L : List Bool -> Bool) (h : InNPtm L) : InNPrm L := by
  have ⟨V, b, hv, hl⟩ := h
  exact ⟨V, b, p_tm_rm V hv, hl⟩

/-- P_RM = P_TM. -/
theorem p_rm_eq_tm (L : List Bool -> Bool) : InPrm L <-> InPtm L :=
  ⟨Found.Pnp399.p_rm_tm L, p_tm_rm L⟩

/-- NP_RM = NP_TM. -/
theorem np_rm_eq_tm (L : List Bool -> Bool) : InNPrm L <-> InNPtm L :=
  ⟨Found.Pnp399.np_rm_tm L, np_tm_rm L⟩

end Found.Pnp411

#print axioms Found.Pnp411.dec_tm_rm
#print axioms Found.Pnp411.p_tm_rm
#print axioms Found.Pnp411.np_tm_rm
#print axioms Found.Pnp411.p_rm_eq_tm
#print axioms Found.Pnp411.np_rm_eq_tm
