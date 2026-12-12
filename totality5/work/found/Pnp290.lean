/-
  T330 piece 290. found/Pnp290 -- the track machine of a closed program never moves left from
  cell 0 (route W, step W4c (2)).

  A program is closed when every jump target is below its length and no push is its last
  instruction. For a closed program p with |p| <= W, every configuration reached from the start
  tape (home at cell 0) in state code W 0 is in one of three kinds: code pc with pc < |p|;
  ist pc with pc < |p| on a cell >= 1; qst pc of a pop on a cell >= 1 (good_step, by the
  transition table of Pnp56 and the marks of Pnp57.Inv). At cell 0 the state is therefore a
  code state, which reads no present bit there and moves right. So every step is LeftOK
  (Pnp288), the condition for shifting the run by one cell.
    * TL, Closed, GoodQ, sym_bit, lt_some, pos_succ, good_step, good_run, all_leftOK.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp288
import found.Pnp289
import found.Pnp58

namespace Found.Pnp290

open Found.Pnp7 (nthd)
open Found.Pnp12 (selN)
open Found.Pnp20 (Ins nthI selR)
open Found.Pnp43
open Found.Pnp44 (TCk tmStep tmRun)
open Found.Pnp53 (bsel)
open Found.Pnp55 (anyT anyT_false)
open Found.Pnp56 (mach code ist qst thm cnt cnt_thm trA trV trA_lt nxt rt iNext iRt qNext)
open Found.Pnp57 (Inv inv_run)
open Found.Pnp288 (LeftOK)

/-- Targets of instruction i of a program of length n stay inside. -/
def TL (n i : Nat) : Ins -> Prop
  | .push _ _ => i + 1 < n
  | .pop _ e z o => e < n /\ z < n /\ o < n
  | .jmp l => l < n

def Closed (p : List Ins) : Prop := forall i ins, nthI p i = some ins -> TL p.length i ins

/-- The three kinds of reachable configurations. -/
def GoodQ (p : List Ins) (W : Nat) (c : TCk) : Prop :=
  (Exists fun pc => pc < p.length /\ c.q = code W pc) \/
  (Exists fun pc => pc < p.length /\ c.q = ist W pc /\ 1 <= c.pos) \/
  (Exists fun pc => Exists fun rr => Exists fun e => Exists fun z => Exists fun o =>
    nthI p pc = some (Ins.pop rr e z o) /\ c.q = qst W pc /\ 1 <= c.pos)

theorem sym_bit (M : TMk) (t : Tape) (pos i : Nat) (hi : i < M.k + 1) : nthd (symAt M t pos) i = t pos i := by
  show nthd (Found.Pnp1.read (t pos) 0 (M.k + 1)) i = t pos i
  rw [Found.Pnp12.nthd_read (t pos) (M.k + 1) 0 i hi, Nat.zero_add]

theorem lt_some : forall (p : List Ins) (i : Nat), i < p.length -> Exists fun ins => nthI p i = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, 0, _ => Exists.intro a rfl
  | _ :: p, i + 1, h => lt_some p i (Nat.lt_of_succ_lt_succ h)

theorem pos_succ (n : Nat) (h : 1 <= n) : Exists fun p => n = p + 1 := by
  cases n with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ p => exact Exists.intro p rfl

section
variable (p : List Ins) (R W : Nat) (hW : p.length <= W) (hcl : Closed p)
include hW hcl

theorem good_step (c : TCk) (hinv : Inv c.tape R 0) (hg : GoodQ p W c) :
    GoodQ p W (tmStep (mach p R W) c) /\ LeftOK (mach p R W) c := by
  have hk : forall i, i < R -> trA i < (mach p R W).k + 1 := fun i hi => trA_lt R i hi
  have h1k : 1 < (mach p R W).k + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ _)
  cases hg with
  | inl h =>
    have ⟨pc, hpc, hq⟩ := h
    have eq : (tmStep (mach p R W) c).q =
        selR (anyT (symAt (mach p R W) c.tape c.pos) trA R) (code W pc) (ist W pc) := by
      show nxt p R W c.q (symAt (mach p R W) c.tape c.pos) = _
      rw [hq]
      rfl
    have ep : (tmStep (mach p R W) c).pos =
        selN (!(anyT (symAt (mach p R W) c.tape c.pos) trA R)) (c.pos + 1) (c.pos - 1) := by
      show selN (rt p R c.q (symAt (mach p R W) c.tape c.pos)) (c.pos + 1) (c.pos - 1) = _
      rw [hq]
      rfl
    cases ha : anyT (symAt (mach p R W) c.tape c.pos) trA R with
    | false =>
      refine And.intro (Or.inr (Or.inl (Exists.intro pc (And.intro hpc (And.intro ?_ ?_))))) (Or.inl ?_)
      · rw [eq, ha]; rfl
      · rw [ep, ha]; exact Nat.succ_le_succ (Nat.zero_le _)
      · show rt p R c.q (symAt (mach p R W) c.tape c.pos) = true
        rw [hq]
        show (!(anyT (symAt (mach p R W) c.tape c.pos) trA R)) = true
        rw [ha]
        rfl
    | true =>
      refine And.intro (Or.inl (Exists.intro pc (And.intro hpc ?_))) ?_
      · rw [eq, ha]; rfl
      · cases hpos : c.pos with
        | zero =>
          have hf : anyT (symAt (mach p R W) c.tape c.pos) trA R = false :=
            anyT_false _ trA R (fun i hi => by
              rw [sym_bit _ _ _ _ (hk i hi), hpos]
              exact hinv.2.2.2.2 i hi)
          rw [hf] at ha
          exact Bool.noConfusion ha
        | succ q => exact Or.inr (Exists.intro q hpos)
  | inr h =>
    cases h with
    | inl h =>
      have ⟨pc, hpc, hq, hp1⟩ := h
      have hcnt : cnt (thm W pc) = pc := cnt_thm W pc (Nat.le_trans (Nat.le_of_lt hpc) hW)
      have ⟨ins, hins⟩ := lt_some p pc hpc
      have hl : LeftOK (mach p R W) c := Or.inr (pos_succ c.pos hp1)
      have eq : (tmStep (mach p R W) c).q = iNext W (thm W pc) (symAt (mach p R W) c.tape c.pos) (some ins) := by
        show nxt p R W c.q (symAt (mach p R W) c.tape c.pos) = _
        rw [hq]
        show iNext W (thm W pc) (symAt (mach p R W) c.tape c.pos) (nthI p (cnt (thm W pc))) = _
        rw [hcnt, hins]
      have ep : (tmStep (mach p R W) c).pos =
          selN (iRt (symAt (mach p R W) c.tape c.pos) (some ins)) (c.pos + 1) (c.pos - 1) := by
        show selN (rt p R c.q (symAt (mach p R W) c.tape c.pos)) (c.pos + 1) (c.pos - 1) = _
        rw [hq]
        show selN (iRt (symAt (mach p R W) c.tape c.pos) (nthI p (cnt (thm W pc)))) _ _ = _
        rw [hcnt, hins]
      have htl := hcl pc ins hins
      refine And.intro ?_ hl
      cases ins with
      | push rr b =>
        cases hb : nthd (symAt (mach p R W) c.tape c.pos) (trA rr) with
        | true =>
          refine Or.inr (Or.inl (Exists.intro pc (And.intro hpc (And.intro ?_ ?_))))
          · rw [eq]
            show selR (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ _ = _
            rw [hb]; rfl
          · rw [ep]
            show 1 <= selN (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ _
            rw [hb]; exact Nat.succ_le_succ (Nat.zero_le _)
        | false =>
          refine Or.inl (Exists.intro (pc + 1) (And.intro htl ?_))
          rw [eq]
          show selR (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ (code W (cnt (thm W pc) + 1)) = _
          rw [hb, hcnt]; rfl
      | jmp l =>
        exact Or.inl (Exists.intro l (And.intro htl (by rw [eq]; rfl)))
      | pop rr e z o =>
        cases hb : nthd (symAt (mach p R W) c.tape c.pos) (trA rr) with
        | true =>
          refine Or.inr (Or.inl (Exists.intro pc (And.intro hpc (And.intro ?_ ?_))))
          · rw [eq]
            show selR (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ _ = _
            rw [hb]; rfl
          · rw [ep]
            show 1 <= selN (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ _
            rw [hb]; exact Nat.succ_le_succ (Nat.zero_le _)
        | false =>
          have eq2 : (tmStep (mach p R W) c).q =
              selR (nthd (symAt (mach p R W) c.tape c.pos) 1) (code W e) (qst W pc) := by
            rw [eq]
            show selR (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ _ = _
            rw [hb]; rfl
          cases h1 : nthd (symAt (mach p R W) c.tape c.pos) 1 with
          | true => exact Or.inl (Exists.intro e (And.intro htl.1 (by rw [eq2, h1]; rfl)))
          | false =>
            refine Or.inr (Or.inr (Exists.intro pc (Exists.intro rr (Exists.intro e (Exists.intro z
              (Exists.intro o (And.intro hins (And.intro (by rw [eq2, h1]; rfl) ?_))))))))
            rw [ep]
            show 1 <= selN (nthd (symAt (mach p R W) c.tape c.pos) (trA rr)) _ (c.pos - 1)
            rw [hb]
            have h1' : c.tape c.pos 1 = false := (sym_bit _ _ _ 1 h1k).symm.trans h1
            have ⟨q, hq'⟩ := pos_succ c.pos hp1
            cases q with
            | zero =>
              rw [hq'] at h1'
              have h11 : c.tape (0 + 1) 1 = true := hinv.2.2.1
              rw [h11] at h1'
              exact Bool.noConfusion h1'
            | succ q =>
              show 1 <= selN false (c.pos + 1) (c.pos - 1)
              rw [hq']
              exact Nat.succ_le_succ (Nat.zero_le _)
    | inr h =>
      have ⟨pc, rr, e, z, o, hins, hq, hp1⟩ := h
      have hpc : pc < p.length := Found.Pnp289.nthI_lt p pc _ hins
      have hcnt : cnt (thm W pc) = pc := cnt_thm W pc (Nat.le_trans (Nat.le_of_lt hpc) hW)
      have htl := hcl pc _ hins
      refine And.intro ?_ (Or.inr (pos_succ c.pos hp1))
      have eq : (tmStep (mach p R W) c).q =
          code W (bsel (nthd (symAt (mach p R W) c.tape c.pos) (trV R rr)) o z) := by
        show nxt p R W c.q (symAt (mach p R W) c.tape c.pos) = _
        rw [hq]
        show qNext R W (thm W pc) (symAt (mach p R W) c.tape c.pos) (nthI p (cnt (thm W pc))) = _
        rw [hcnt, hins]
        rfl
      cases hb : nthd (symAt (mach p R W) c.tape c.pos) (trV R rr) with
      | true => exact Or.inl (Exists.intro o (And.intro htl.2.2 (by rw [eq, hb]; rfl)))
      | false => exact Or.inl (Exists.intro z (And.intro htl.2.1 (by rw [eq, hb]; rfl)))

theorem good_run (c : TCk) (hinv : Inv c.tape R 0) (hg : GoodQ p W c) :
    forall n, GoodQ p W (tmRun (mach p R W) n c)
  | 0 => hg
  | n + 1 => (good_step p R W hW hcl (tmRun (mach p R W) n c) (inv_run p R W 0 n c hinv)
      (good_run c hinv hg n)).1

/-- From the start tape in state code W 0, no step moves left from cell 0. -/
theorem all_leftOK (h0 : 0 < p.length) (x : Nat -> List Bool) :
    forall t, LeftOK (mach p R W) (tmRun (mach p R W) t (TCk.mk (Found.Pnp58.startT R x) 0 (code W 0))) := by
  intro t
  have hinv : Inv (Found.Pnp58.startT R x) R 0 := Found.Pnp58.start_inv R x
  have hg : GoodQ p W (TCk.mk (Found.Pnp58.startT R x) 0 (code W 0)) := Or.inl (Exists.intro 0 (And.intro h0 rfl))
  exact (good_step p R W hW hcl _ (inv_run p R W 0 t _ hinv) (good_run p R W hW hcl _ hinv hg t)).2

end

end Found.Pnp290

#print axioms Found.Pnp290.sym_bit
#print axioms Found.Pnp290.lt_some
#print axioms Found.Pnp290.pos_succ
#print axioms Found.Pnp290.good_step
#print axioms Found.Pnp290.good_run
#print axioms Found.Pnp290.all_leftOK
