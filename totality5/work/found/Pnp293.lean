/-
  T330 piece 293. found/Pnp293 -- states of fixed length (route W, step W4c (2)).

  The Cook--Levin tableau of Pnp44 needs a machine whose next state always has m bits. The track
  machine of Pnp56 has this only on well-formed states. padM M cuts or pads every next state to
  M.m bits (fixLen); on a configuration whose next state already has M.m bits it steps exactly as
  M (step_pad). For a closed program every reachable configuration is good (Pnp290.GoodQ), so its
  next state has W + 2 bits and the runs of padM (mach p R W) and mach p R W from the start tape
  coincide (run_pad).
    * fixLen, padM, fixLen_len, fixLen_id, step_pad, good_len, run_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp292

namespace Found.Pnp293

open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp44 (TCk tmStep tmRun)
open Found.Pnp56 (mach code ist qst thm thm_len)
open Found.Pnp57 (Inv inv_run)
open Found.Pnp290 (Closed GoodQ good_step good_run)

/-- Cut or pad (with false) to exactly m bits. -/
def fixLen : Nat -> List Bool -> List Bool
  | 0, _ => []
  | m + 1, [] => false :: fixLen m []
  | m + 1, a :: l => a :: fixLen m l

def padM (M : TMk) : TMk := TMk.mk M.m M.k (fun a s => fixLen M.m (M.next a s)) M.write M.right

theorem fixLen_len : forall (m : Nat) (l : List Bool), (fixLen m l).length = m
  | 0, _ => rfl
  | m + 1, [] => congrArg Nat.succ (fixLen_len m [])
  | m + 1, _ :: l => congrArg Nat.succ (fixLen_len m l)

theorem fixLen_id : forall (m : Nat) (l : List Bool), l.length = m -> fixLen m l = l
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | m + 1, a :: l, h => congrArg (List.cons a) (fixLen_id m l (Nat.succ.inj h))

theorem step_pad (M : TMk) (c : TCk) (h : (M.next c.q (symAt M c.tape c.pos)).length = M.m) :
    tmStep (padM M) c = tmStep M c := by
  show TCk.mk (tapeN M c.tape c.pos c.q) (posN M c.tape c.pos c.q)
    (fixLen M.m (M.next c.q (symAt M c.tape c.pos))) = TCk.mk (tapeN M c.tape c.pos c.q) (posN M c.tape c.pos c.q)
    (M.next c.q (symAt M c.tape c.pos))
  rw [fixLen_id M.m _ h]

/-- Good states have W + 2 bits. -/
theorem good_len (p : List Ins) (W : Nat) (c : TCk) (hg : GoodQ p W c) : c.q.length = W + 2 := by
  cases hg with
  | inl h => have ⟨pc, _, hq⟩ := h; rw [hq]; exact congrArg (fun t => t + 2) (thm_len W pc)
  | inr h =>
    cases h with
    | inl h => have ⟨pc, _, hq, _⟩ := h; rw [hq]; exact congrArg (fun t => t + 2) (thm_len W pc)
    | inr h => have ⟨pc, _, _, _, _, _, hq, _⟩ := h; rw [hq]; exact congrArg (fun t => t + 2) (thm_len W pc)

theorem run_pad (p : List Ins) (R W : Nat) (hW : p.length <= W) (hcl : Closed p) (c : TCk)
    (hinv : Inv c.tape R 0) (hg : GoodQ p W c) :
    forall t, tmRun (padM (mach p R W)) t c = tmRun (mach p R W) t c
  | 0 => rfl
  | t + 1 => by
    show tmStep (padM (mach p R W)) (tmRun (padM (mach p R W)) t c) = tmStep (mach p R W) (tmRun (mach p R W) t c)
    rw [run_pad p R W hW hcl c hinv hg t]
    apply step_pad
    have g1 := (good_step p R W hW hcl (tmRun (mach p R W) t c) (inv_run p R W 0 t c hinv)
      (good_run p R W hW hcl c hinv hg t)).1
    exact good_len p W _ g1

end Found.Pnp293

#print axioms Found.Pnp293.fixLen_len
#print axioms Found.Pnp293.fixLen_id
#print axioms Found.Pnp293.step_pad
#print axioms Found.Pnp293.good_len
#print axioms Found.Pnp293.run_pad
