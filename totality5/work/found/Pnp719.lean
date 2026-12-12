/-
  T330 piece 719. found/Pnp719 -- a register program run on its track machine from home h, read at
  any time after it halts (route (a)-3, step (a3-2): one circuit depth T for all inputs of a length).

  If the program D, started at pc 0 on the registers x, reaches pc |D| with registers y in N steps
  (Pnp21.Runs), then its track machine (width |D|, Pnp56), started on the start tape moved to home h
  (Pnp712), has after any time t >= K the registers y laid from cell h + 1, for one K bounded by
  N * pe stepE (regSz x R + N) (rm_frozen): up to K this is Pnp57.rm_on_tm, after K the tape is frozen
  (Pnp717) and laid lists only look at the register tracks (lay_teq).
    * lay_teq, regs_teq, rm_frozen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp717
import found.Pnp399

namespace Found.Pnp719

open Found.Pnp3 (pe)
open Found.Pnp20 (Ins Cfg run)
open Found.Pnp43 (TMk Tape)
open Found.Pnp44 (TCk tmRun)
open Found.Pnp45 (TEq)
open Found.Pnp47 (Lay)
open Found.Pnp53 (RegsAt)
open Found.Pnp54 (regSz stepE)
open Found.Pnp56 (trA trV code mach cnt_thm)
open Found.Pnp57 (ProgOK rm_on_tm)
open Found.Pnp58 (startT regs_ext)
open Found.Pnp712 (shT start_S2h)
open Found.Pnp717 (frozen)

/-- Laid lists on two tracks below k + 1 only look at those tracks. -/
theorem lay_teq (M : TMk) (t u : Tape) (h : TEq M t u) (a v : Nat) (ha : a < M.k + 1) (hv : v < M.k + 1) :
    forall (L : List Bool) (p : Nat), Lay u a v p L -> Lay t a v p L
  | [], _, hl => fun j hj => (h j a ha).trans (hl j hj)
  | _ :: L, p, hl => ⟨(h p a ha).trans hl.1, (h p v hv).trans hl.2.1, lay_teq M t u h a v ha hv L (p + 1) hl.2.2⟩

theorem trA_lt (R i : Nat) (hi : i < R) : trA i < R + R + 1 + 1 :=
  Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ hi))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_left R R)))

theorem trV_lt (R i : Nat) (hi : i < R) : trV R i < R + R + 1 + 1 :=
  Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.add_lt_add_right hi R))

theorem regs_teq (D : List Ins) (R W h : Nat) (t u : Tape) (hT : TEq (mach D R W) t u) (y : Nat -> List Bool)
    (hu : RegsAt u trA (trV R) R h y) : RegsAt t trA (trV R) R h y :=
  fun i hi => lay_teq (mach D R W) t u hT (trA i) (trV R i) (trA_lt R i hi) (trV_lt R i hi) _ _ (hu i hi)

/-- After the halting time the registers stay laid from cell h + 1. -/
theorem rm_frozen (D : List Ins) (R h : Nat) (hok : ProgOK D R) (N : Nat) (x y : Nat -> List Bool)
    (hr : Found.Pnp21.Runs D N 0 x D.length y) :
    Exists fun K => K <= N * pe stepE (regSz x R + N) /\ forall t, K <= t ->
      RegsAt (tmRun (mach D R D.length) t (TCk.mk (shT h (startT R x)) h (code D.length 0))).tape trA (trV R) R h y := by
  obtain ⟨K, hK, hS⟩ := rm_on_tm D R D.length h (Nat.le_refl _) hok N _ (Cfg.mk 0 x) (start_S2h D R D.length 0 h x)
  refine ⟨K, hK, fun t ht => ?_⟩
  obtain ⟨d, hd⟩ := Found.Pnp58.le_ex K t ht
  have hq : (tmRun (mach D R D.length) K (TCk.mk (shT h (startT R x)) h (code D.length 0))).q = code D.length D.length := by
    rw [hS.1.2.1, hr.1]
  have hn : Found.Pnp20.nthI D (Found.Pnp56.cnt (Found.Pnp56.thm D.length D.length)) = none := by
    rw [cnt_thm D.length D.length (Nat.le_refl _)]
    exact Found.Pnp399.nthI_len D
  have fz := frozen D R D.length D.length hn _ (Or.inl hq) d
  rw [hd, <- Found.Pnp46.run_add]
  exact regs_teq D R D.length h _ _ fz.2 y (regs_ext _ R h _ y hr.2 hS.1.2.2)

end Found.Pnp719

#print axioms Found.Pnp719.lay_teq
#print axioms Found.Pnp719.trA_lt
#print axioms Found.Pnp719.trV_lt
#print axioms Found.Pnp719.regs_teq
#print axioms Found.Pnp719.rm_frozen
