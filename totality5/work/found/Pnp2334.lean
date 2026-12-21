/-
  T330 piece 2334. found/Pnp2334 -- the run record check with one sorted pass per register (cell 3, local check of a
  run record).

  For register r the operations A_r = ann |inpR x r| (opsOf p r 0 t) have |t| entries and levels below L = |x| + |t|.
  reg_iff: the stack check of register r holds exactly when the height check of A_r holds and, for every padding of
  the right shape that brings the key list to a power-of-two length, the sorting network followed by one pass cK
  accepts (B = |t| + 1 steps). rec_pass: RecOk p x t holds exactly when every register r < regB p passes this and
  the replay of the program counter reaches the end. So the record check is local: heights by adjacent pairs, and the
  stack contents by a Batcher network and one left-to-right pass.
    * len_ann, opsR, len_opsR, regPass, reg_iff, rec_pass.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2333
import found.Pnp2309

namespace Found.Pnp2334

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp2303 (Op ann hOK)
open Found.Pnp2305 (Ev lev chkE)
open Found.Pnp2311 (srtB)
open Found.Pnp2324 (evI)
open Found.Pnp2326 (kA)
open Found.Pnp2328 (cK)
open Found.Pnp2332 (lvlt_ann reg_sorted)
open Found.Pnp2333 (PadOk pad_exists)
open Found.Pnp2304 (opsOf len_opsOf)

theorem len_ann : forall (ops : List Op) (h : Nat), (ann h ops).length = ops.length
  | [], _ => rfl
  | .psh _ :: t, h => congrArg Nat.succ (len_ann t (h + 1))
  | .pp none :: t, h => congrArg Nat.succ (len_ann t h)
  | .pp (some _) :: t, h => congrArg Nat.succ (len_ann t (Nat.pred h))
  | .sk :: t, h => congrArg Nat.succ (len_ann t h)

/-- The operation list of register r. -/
def opsR (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) : List (Op × Nat) :=
  ann (Found.Pnp59.inpR x r).length (opsOf p r 0 t)

theorem len_opsR (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) : (opsR p x t r).length = t.length := by
  show (ann _ (opsOf p r 0 t)).length = t.length
  rw [len_ann, len_opsOf]

/-- One register passes: heights, and the sorted pass for every padding of the right shape and length. -/
def regPass (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) : Prop :=
  hOK (opsR p x t r) = true /\
    forall (k : Nat) (pad : List Nat), (kA (t.length + 1) (evI 0 (opsR p x t r)) ++ pad).length = 2 ^ k ->
      PadOk (t.length + 1) (x.length + t.length) pad ->
      cK (t.length + 1) (fun l => Found.Pnp2309.inie x (r, l)) none none
        (srtB k (kA (t.length + 1) (evI 0 (opsR p x t r)) ++ pad)) = true

theorem reg_iff (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) :
    Iff (Found.Pnp2300.stk p r 0 (Found.Pnp59.inpR x r) t = true) (regPass p x t r) := by
  have hst := Found.Pnp2307.stk_levels p r 0 (Found.Pnp59.inpR x r) t
  have hA : 0 + (opsR p x t r).length <= t.length + 1 := by
    rw [Nat.zero_add, len_opsR]; exact Nat.le_succ _
  have hs : (Found.Pnp59.inpR x r).length + (opsOf p r 0 t).length <= x.length + t.length := by
    rw [len_opsOf]; exact Nat.add_le_add_right (Found.Pnp2309.len_inpR x r) _
  have hL := lvlt_ann (x.length + t.length) (opsOf p r 0 t) (Found.Pnp59.inpR x r).length 0 hs
  have hB : 0 < t.length + 1 := Nat.zero_lt_succ _
  -- the level conditions below |s| + |t| and below |x| + |t| agree
  have hlev : Iff (forall l, l < (Found.Pnp59.inpR x r).length + t.length ->
        chkE (Found.Pnp2309.inie x (r, l)) (lev l (opsR p x t r)) = true)
      (forall l, l < x.length + t.length -> chkE (Found.Pnp2309.inie x (r, l)) (lev l (opsR p x t r)) = true) := by
    refine Iff.intro (fun h l hl => ?_) (fun h l hl => h l (Nat.lt_of_lt_of_le hl
      (Nat.add_le_add_right (Found.Pnp2309.len_inpR x r) _)))
    cases Nat.lt_or_ge l ((Found.Pnp59.inpR x r).length + t.length) with
    | inl h2 => exact h l h2
    | inr h2 =>
      have h3 : (Found.Pnp59.inpR x r).length + (opsOf p r 0 t).length <= l := by rw [len_opsOf]; exact h2
      show chkE _ (lev l (ann _ (opsOf p r 0 t))) = true
      rw [Found.Pnp2307.lev_big l (opsOf p r 0 t) _ h3]
      rfl
  refine hst.trans (Iff.intro (fun h => ⟨h.1, fun k pad hlen hp => ?_⟩) (fun h => ⟨h.1, ?_⟩))
  · exact (reg_sorted k _ _ _ _ pad hlen hA hL hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).mpr (hlev.mp h.2)
  · match pad_exists (t.length + 1) (x.length + t.length) hB (kA (t.length + 1) (evI 0 (opsR p x t r))) with
    | ⟨k, pad, hlen, hp⟩ =>
      exact hlev.mpr ((reg_sorted k _ _ _ _ pad hlen hA hL hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).mp (h.2 k pad hlen hp))

/-- The record check: every register passes its local sorted check, and the replay reaches the end. -/
theorem rec_pass (p : List Ins) (x : List Bool) (t : List (Option Bool)) :
    Iff (Found.Pnp2302.RecOk p x t)
      ((forall r, r < Found.Pnp2302.regB p -> regPass p x t r) /\ Found.Pnp2300.replay p 0 t = p.length) :=
  Iff.intro (fun h => ⟨fun r hr => (reg_iff p x t r).mp (h.1 r hr), h.2⟩)
    (fun h => ⟨fun r hr => (reg_iff p x t r).mpr (h.1 r hr), h.2⟩)

end Found.Pnp2334
#print axioms Found.Pnp2334.len_ann
#print axioms Found.Pnp2334.opsR
#print axioms Found.Pnp2334.len_opsR
#print axioms Found.Pnp2334.regPass
#print axioms Found.Pnp2334.reg_iff
#print axioms Found.Pnp2334.rec_pass
