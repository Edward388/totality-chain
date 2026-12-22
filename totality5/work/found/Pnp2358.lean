/-
  T330 piece 2358. found/Pnp2358 -- the replay loop over the whole record (cell 3, step (S0')).

  loopP xD xR: a jump to the loop head at 217, the round rndP (Pnp2353) at offset 1 whose next-round exit is the head,
  and the head (5 instructions): pop register 30; empty means the record is done (exit xD), otherwise push the bit
  back and run the round. head_run: on a non-empty record the head takes 3 steps and leaves every register as it
  was. loop_run: for a well-formed program p (WF, Pnp2352), pc <= |p| and the invariant with the code of a record t,
  the loop reaches xD with the invariant at the end counter and stack of stkO (Pnp2357) and every register outside
  20--34 kept when stkO is some, and reaches the reject exit 208 + xR when stkO is none, within
  |t| (rb p r + 3) + 1 steps.
    * headT, loopP, head_run, LR, keep_trans, loop_bnd, loop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2357
import lib.Semi

namespace Found.Pnp2358

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_cons run1_pop_nil)
open Found.Pnp2300 (nextPc stkStep)
open Found.Pnp2338 (ent rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (push_after jmp_after)
open Found.Pnp2346 (memN_false agree)
open Found.Pnp2352 (WF wf_next)
open Found.Pnp2353 (rndP Inv Keep)
open Found.Pnp2354 (Res)
open Found.Pnp2356 (rb round)
open Found.Pnp2357 (stkO stkO_cons)

def headT (xD : Nat) : List Ins := [.pop 30 xD 218 220, .push 30 false, .jmp 1, .push 30 true, .jmp 1]

def loopP (xD xR : Nat) : List Ins := [.jmp 217] ++ ((rndP 9 xR).map (shift 1) ++ headT xD)

set_option maxRecDepth 8000 in
theorem head_run (prog : List Ins) (o xD xR : Nat) (hf : Frag prog o (loopP xD xR)) (e : Option Bool) (w : List Bool)
    (x : Nat -> List Bool) (h : x 30 = ent e ++ w) : Runs prog 3 (o + 217) x (o + 1) x := by
  have ag : forall (b : Bool) (l : List Bool), x 30 = b :: l -> forall i, upd (upd x 30 l) 30 (b :: l) i = x i := by
    intro b l hb
    exact agree _ _ [30] (And.intro (hb.symm) trivial) (fun i hi => by
      have m := memN_false i 30 _ hi
      unfold upd
      rw [m.1]
      rfl)
  cases e with
  | none =>
    have s0 := run1_pop_cons prog (o + 217) 30 (o + xD) (o + 218) (o + 220) (hf 217 _ rfl) x false w h
    have s1 := push_after prog 1 (o + 217) x _ _ s0 30 false (hf 218 _ rfl)
    have s2 := jmp_after prog _ (o + 217) x _ _ s1 (o + 1) (hf 219 _ rfl)
    exact runs_pt prog _ _ x _ _ _ s2 (ag false w h)
  | some b =>
    have s0 := run1_pop_cons prog (o + 217) 30 (o + xD) (o + 218) (o + 220) (hf 217 _ rfl) x true (b :: w) h
    have s1 := push_after prog 1 (o + 217) x _ _ s0 30 true (hf 220 _ rfl)
    have s2 := jmp_after prog _ (o + 217) x _ _ s1 (o + 1) (hf 221 _ rfl)
    exact runs_pt prog _ _ x _ _ _ s2 (ag true (b :: w) h)

/-- The outcome of the loop. -/
def LR (prog p : List Ins) (r : Nat) (x : Nat -> List Bool) (N o xD xR : Nat) (y : Nat -> List Bool) :
    Option (Nat × List Bool) -> Prop
  | some (pf, sf) => Runs prog N (o + 217) x (o + xD) y /\ Inv p pf [] sf r y /\ Keep x y
  | none => Runs prog N (o + 217) x (o + 208 + xR) y

theorem keep_trans (x y z : Nat -> List Bool) (h1 : Keep x y) (h2 : Keep y z) : Keep x z :=
  fun i h => (h2 i h).trans (h1 i h)

theorem loop_bnd (T B N1 N2 : Nat) (h1 : N1 <= B) (h2 : N2 <= T * (B + 3) + 1) :
    3 + N1 + N2 <= (T + 1) * (B + 3) + 1 := by
  have e : (T + 1) * (B + 3) + 1 = (3 + B) + (T * (B + 3) + 1) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_left h1 3) h2

theorem loop_bnd0 (T B N1 : Nat) (h1 : N1 <= B) : 3 + N1 <= (T + 1) * (B + 3) + 1 := by
  have e : (T + 1) * (B + 3) + 1 = (3 + B) + (T * (B + 3) + 1) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_left h1 3) (Nat.le_add_right _ _)

set_option maxRecDepth 8000 in
theorem loop_run (prog : List Ins) (o xD xR : Nat) (hf : Frag prog o (loopP xD xR)) (p : List Ins) (hw : WF p)
    (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool) (x : Nat -> List Bool), pc <= p.length ->
    Inv p pc (rcode t) s r x ->
    Exists fun N => Exists fun y => N <= t.length * (rb p r + 3) + 1 /\ LR prog p r x N o xD xR y (stkO p r pc s t)
  | [], pc, s, x, _, hI => by
    have s0 := run1_pop_nil prog (o + 217) 30 (o + xD) (o + 218) (o + 220) (hf 217 _ rfl) x hI.h30
    exact Exists.intro 1 (Exists.intro x (And.intro (Nat.le_add_left 1 _) (And.intro s0 (And.intro hI (fun _ _ => rfl)))))
  | e :: t, pc, s, x, hpc, hI => by
    have hr : Frag prog (o + 1) (rndP 9 xR) := frag_mid prog o [.jmp 217] (rndP 9 xR) (headT xD) hf
    have s0 := head_run prog o xD xR hf e (rcode t) x hI.h30
    cases round prog (o + 1) 9 xR hr p pc r hpc e (rcode t) s x hI with
    | intro N1 hN1 =>
    cases hN1 with
    | intro y1 hy1 =>
    cases hs : stkStep r (nthI p pc) s e with
    | none =>
      have hres : Runs prog N1 (o + 1) x (o + 1 + 207 + xR) y1 := by
        have q := hy1.2
        rw [hs] at q
        exact q
      have h2 : stkO p r pc s (e :: t) = none := by
        show (match stkStep r (nthI p pc) s e with
          | none => none
          | some s' => stkO p r (nextPc (nthI p pc) pc e) s' t) = none
        rw [hs]
      rw [h2]
      exact Exists.intro _ (Exists.intro y1 (And.intro (loop_bnd0 t.length (rb p r) N1 hy1.1)
        (runs_seq _ 3 N1 _ _ _ _ _ _ s0 hres)))
    | some s' =>
      have hres : Runs prog N1 (o + 1) x (o + 1 + 207 + 9) y1 /\ Inv p (nextPc (nthI p pc) pc e) (rcode t) s' r y1 /\
          Keep x y1 := by
        have q := hy1.2
        rw [hs] at q
        exact q
      rw [stkO_cons p r pc s s' e t hs]
      cases loop_run prog o xD xR hf p hw r t _ s' y1 (wf_next p hw pc hpc e) hres.2.1 with
      | intro N2 hN2 =>
      cases hN2 with
      | intro y hy =>
      have s1 := runs_seq _ 3 N1 _ _ _ _ _ _ s0 hres.1
      refine Exists.intro (3 + N1 + N2) (Exists.intro y (And.intro (loop_bnd t.length (rb p r) N1 N2 hy1.1 hy.1) ?_))
      cases ho : stkO p r (nextPc (nthI p pc) pc e) s' t with
      | none =>
        have q := hy.2
        rw [ho] at q
        exact runs_seq _ _ N2 _ _ _ _ _ _ s1 q
      | some v =>
        cases v with
        | mk pf sf =>
          have q : Runs prog N2 (o + 217) y1 (o + xD) y /\ Inv p pf [] sf r y /\ Keep y1 y := by
            have q0 := hy.2
            rw [ho] at q0
            exact q0
          exact And.intro (runs_seq _ _ N2 _ _ _ _ _ _ s1 q.1) (And.intro q.2.1 (keep_trans x y1 y hres.2.2 q.2.2))

end Found.Pnp2358
#print axioms Found.Pnp2358.headT
#print axioms Found.Pnp2358.loopP
#print axioms Found.Pnp2358.head_run
#print axioms Found.Pnp2358.LR
#print axioms Found.Pnp2358.keep_trans
#print axioms Found.Pnp2358.loop_bnd
#print axioms Found.Pnp2358.loop_bnd0
#print axioms Found.Pnp2358.loop_run
