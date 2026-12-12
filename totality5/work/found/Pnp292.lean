/-
  T330 piece 292. found/Pnp292 -- after the decision the track machine loops and keeps its state
  bit (route W, step W4c (2)).

  When the register program sits on a self-jump jmp pc, its track machine, from state code W pc on
  the home cell, goes right into ist pc on cell 1 and back left into code W pc on cell 0, for ever
  (loop_inv). Both states carry the counter thm W pc, so the state bit 2 + j is the same at every
  later time. For the program PT D of a decision program D (Pnp291) with W = |D| + 3: from the
  start tape of x there is K within the step bound such that at every time t >= K the head is on
  cell 0 or 1 and state bit |D| + 3 is L x (dec_loop).
    * nthI_app_r', run_add, LoopC, loop_step, loop_inv, ist_bit, pcL_le, jmp_at, RD, dec_loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp291

namespace Found.Pnp292

open Found.Pnp3 (pe)
open Found.Pnp7 (nthd)
open Found.Pnp12 (selN)
open Found.Pnp20 (Ins nthI selR)
open Found.Pnp43
open Found.Pnp44 (TCk tmStep tmRun)
open Found.Pnp54 (stepE)
open Found.Pnp55 (anyT anyT_false)
open Found.Pnp56 (mach code ist thm cnt cnt_thm trA trA_lt)
open Found.Pnp57 (Inv inv_run)
open Found.Pnp58 (startT tm_runs le_ex)
open Found.Pnp59 (inpR sumR progOK_sum regSz_inp)
open Found.Pnp280 (DecT)
open Found.Pnp286 (bN tailL len_app3 code_bit)
open Found.Pnp291 (PT pt_runs)

theorem nthI_app_r' (B : List Ins) : forall (A : List Ins) (j : Nat), nthI (A ++ B) (A.length + j) = nthI B j
  | [], j => by
    show nthI B (0 + j) = nthI B j
    rw [Nat.zero_add]
  | a :: A, j => by
    show nthI (a :: (A ++ B)) (A.length + 1 + j) = nthI B j
    rw [Nat.add_right_comm]
    exact nthI_app_r' B A j

theorem run_add (M : TMk) (c : TCk) (K : Nat) : forall d, tmRun M (K + d) c = tmRun M d (tmRun M K c)
  | 0 => rfl
  | d + 1 => congrArg (tmStep M) (run_add M c K d)

/-- On the loop: code W pc on cell 0 or ist W pc on cell 1. -/
def LoopC (W pc : Nat) (c : TCk) : Prop :=
  (c.q = code W pc /\ c.pos = 0) \/ (c.q = ist W pc /\ c.pos = 1)

section
variable (p : List Ins) (R W pc : Nat) (hpc : pc <= W) (hj : nthI p pc = some (Ins.jmp pc))
include hpc hj

theorem loop_step (c : TCk) (hinv : Inv c.tape R 0) (hl : LoopC W pc c) : LoopC W pc (tmStep (mach p R W) c) := by
  cases hl with
  | inl h =>
    have ha : anyT (symAt (mach p R W) c.tape c.pos) trA R = false :=
      anyT_false _ trA R (fun i hi => by
        rw [Found.Pnp290.sym_bit (mach p R W) _ _ _ (trA_lt R i hi), h.2]
        exact hinv.2.2.2.2 i hi)
    refine Or.inr (And.intro ?_ ?_)
    · show Found.Pnp56.nxt p R W c.q (symAt (mach p R W) c.tape c.pos) = _
      rw [h.1]
      show selR (anyT (symAt (mach p R W) c.tape c.pos) trA R) (code W pc) (ist W pc) = _
      rw [ha]
      rfl
    · show selN (Found.Pnp56.rt p R c.q (symAt (mach p R W) c.tape c.pos)) (c.pos + 1) (c.pos - 1) = 1
      rw [h.1]
      show selN (!(anyT (symAt (mach p R W) c.tape c.pos) trA R)) (c.pos + 1) (c.pos - 1) = 1
      rw [ha, h.2]
      rfl
  | inr h =>
    have hcnt : cnt (thm W pc) = pc := cnt_thm W pc hpc
    refine Or.inl (And.intro ?_ ?_)
    · show Found.Pnp56.nxt p R W c.q (symAt (mach p R W) c.tape c.pos) = _
      rw [h.1]
      show Found.Pnp56.iNext W (thm W pc) (symAt (mach p R W) c.tape c.pos) (nthI p (cnt (thm W pc))) = _
      rw [hcnt, hj]
      rfl
    · show selN (Found.Pnp56.rt p R c.q (symAt (mach p R W) c.tape c.pos)) (c.pos + 1) (c.pos - 1) = 0
      rw [h.1]
      show selN (Found.Pnp56.iRt (symAt (mach p R W) c.tape c.pos) (nthI p (cnt (thm W pc)))) (c.pos + 1) (c.pos - 1) = 0
      rw [hcnt, hj, h.2]
      rfl

theorem loop_inv (c : TCk) (hinv : Inv c.tape R 0) (hl : LoopC W pc c) :
    forall d, LoopC W pc (tmRun (mach p R W) d c)
  | 0 => hl
  | d + 1 => loop_step p R W pc hpc hj _ (inv_run p R W 0 d c hinv) (loop_inv c hinv hl d)

end

theorem ist_bit (W pc j : Nat) : nthd (ist W pc) (j + 2) = nthd (code W pc) (j + 2) := rfl

theorem pcL_le (n : Nat) : forall b : Bool, n + 1 + bN b <= n + 3
  | false => Nat.le_of_lt (Found.Pnp291.lt13 n)
  | true => Nat.le_of_lt (Found.Pnp291.lt23 n)

theorem jmp_at (D : List Ins) : forall b : Bool,
    nthI (PT D) (D.length + 1 + bN b) = some (Ins.jmp (D.length + 1 + bN b))
  | false => by
    show nthI (D ++ tailL D.length) (D.length + 1) = _
    rw [nthI_app_r']
    rfl
  | true => by
    show nthI (D ++ tailL D.length) (D.length + 2) = _
    rw [nthI_app_r']
    rfl

def RD (D : List Ins) : Nat := 14 + (sumR (PT D) + 3)

/-- After the decision, the head stays on cells 0 and 1 and state bit |D| + 3 is the answer. -/
theorem dec_loop (D : List Ins) (T : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T L) (x : List Bool) :
    Exists fun K => K <= (T x.length + 1) * pe stepE (x.length + (T x.length + 1)) /\
      forall t, K <= t ->
        ((tmRun (mach (PT D) (RD D) (D.length + 3)) t
            (TCk.mk (startT (RD D) (inpR x)) 0 (code (D.length + 3) 0))).pos = 0 \/
         (tmRun (mach (PT D) (RD D) (D.length + 3)) t
            (TCk.mk (startT (RD D) (inpR x)) 0 (code (D.length + 3) 0))).pos = 1) /\
        nthd (tmRun (mach (PT D) (RD D) (D.length + 3)) t
            (TCk.mk (startT (RD D) (inpR x)) 0 (code (D.length + 3) 0))).q (D.length + 3) = L x := by
  have ⟨N, y, hN, hr⟩ := pt_runs D T L hD x
  have hp : (PT D).length <= D.length + 3 := Nat.le_of_eq (len_app3 _ _ _ D)
  have ⟨K, hK, h1, h2, _⟩ := tm_runs (PT D) (RD D) (D.length + 3) hp (progOK_sum (PT D)) N 0 _ (inpR x) y hr
  have e : Found.Pnp54.regSz (inpR x) (RD D) = x.length := regSz_inp x (sumR (PT D) + 3)
  rw [e] at hK
  refine Exists.intro K (And.intro (Nat.le_trans hK (Found.Pnp285.mul_mono N _ x.length hN)) ?_)
  intro t ht
  have ⟨d, ed⟩ := le_ex K t ht
  have hinv := inv_run (PT D) (RD D) (D.length + 3) 0 K (TCk.mk (startT (RD D) (inpR x)) 0 (code (D.length + 3) 0))
    (Found.Pnp58.start_inv (RD D) (inpR x))
  have hl := loop_inv (PT D) (RD D) (D.length + 3) _ (pcL_le D.length (L x)) (jmp_at D (L x)) _ hinv
    (Or.inl (And.intro h2 h1)) d
  rw [ed, run_add]
  cases hl with
  | inl h =>
    refine And.intro (Or.inl h.2) ?_
    rw [h.1]
    exact code_bit D.length (L x)
  | inr h =>
    refine And.intro (Or.inr h.2) ?_
    rw [h.1]
    exact (ist_bit (D.length + 3) _ (D.length + 1)).trans (code_bit D.length (L x))

end Found.Pnp292

#print axioms Found.Pnp292.nthI_app_r'
#print axioms Found.Pnp292.run_add
#print axioms Found.Pnp292.loop_step
#print axioms Found.Pnp292.loop_inv
#print axioms Found.Pnp292.ist_bit
#print axioms Found.Pnp292.pcL_le
#print axioms Found.Pnp292.jmp_at
#print axioms Found.Pnp292.dec_loop
