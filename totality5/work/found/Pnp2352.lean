/-
  T330 piece 2352. found/Pnp2352 -- the pure facts that tie the replay fragments to the register check of Pnp2300
  (cell 3, step (S0'): replay verifier).

  beq_symm: Nat.beq is symmetric. push_spec, pop_spec: the stack produced by PUSH-ACT (selS, Pnp2349) and POP-ACT
  (popRes, Pnp2350) is exactly stkStep of Pnp2300 for the replayed register. enc_mid, enc_end: the program code
  splits at every counter pc < |p| as cat p1 ++ encI i ++ c' with |p1| = pc and nthI p pc = some i, and at pc = |p| as
  cat p ++ [true, true]. rev_rev: moving a reversed prefix back restores the code (revApp (revApp a d) c =
  revApp d (a ++ c)). WF p: every jump target is at most |p|; wf_next: from pc <= |p| the next counter stays <= |p|.
    * beq_symm, push_spec, pop_spec, enc_mid, enc_end, nth_end, rev_rev, tgt, WF, wf_nth, wf_next.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2351
import lib.Semi

namespace Found.Pnp2352

set_option autoImplicit false

open Found.Pnp20 (Ins revApp nthI)
open Found.Pnp238 (encI encP app_assoc')
open Found.Pnp2300 (nextPc stkStep obs tl beqO)
open Found.Pnp2342 (cat)
open Found.Pnp2349 (selS)
open Found.Pnp2350 (popRes)

theorem beq_symm : forall a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_symm a b

theorem push_spec (r r0 : Nat) (b : Bool) (s : List Bool) (o : Option Bool) :
    stkStep r (some (.push r0 b)) s o = some (selS (Nat.beq r0 r) b s) := by
  show (match Nat.beq r r0 with
    | true => some (b :: s)
    | false => some s) = _
  rw [beq_symm r r0]
  cases Nat.beq r0 r with
  | true => rfl
  | false => rfl

theorem pop_spec (r r0 e z w : Nat) (s : List Bool) (o : Option Bool) :
    stkStep r (some (.pop r0 e z w)) s o = popRes (Nat.beq r0 r) o s := by
  show (match Nat.beq r r0 with
    | false => some s
    | true => match beqO (obs s) o with
      | true => some (tl s)
      | false => none) = _
  rw [beq_symm r r0]
  cases Nat.beq r0 r with
  | false => rfl
  | true =>
    cases o with
    | none =>
      cases s with
      | nil => rfl
      | cons c t => rfl
    | some b =>
      cases b with
      | false =>
        cases s with
        | nil => rfl
        | cons c t =>
          cases c with
          | false => rfl
          | true => rfl
      | true =>
        cases s with
        | nil => rfl
        | cons c t =>
          cases c with
          | false => rfl
          | true => rfl

theorem enc_mid : forall (p : List Ins) (pc : Nat) (i : Ins), nthI p pc = some i ->
    Exists fun p1 : List Ins => Exists fun c : List Bool => p1.length = pc /\ encP p = cat p1 ++ (encI i ++ c)
  | [], _, _, h => by cases h
  | j :: p, 0, i, h => by
    cases h
    exact Exists.intro [] (Exists.intro (encP p) (And.intro rfl rfl))
  | j :: p, pc + 1, i, h =>
    match enc_mid p pc i h with
    | Exists.intro p1 (Exists.intro c hc) => by
      refine Exists.intro (j :: p1) (Exists.intro c (And.intro (congrArg Nat.succ hc.1) ?_))
      show encI j ++ encP p = (encI j ++ cat p1) ++ (encI i ++ c)
      rw [hc.2, app_assoc']

theorem enc_end : forall p : List Ins, encP p = cat p ++ [true, true]
  | [] => rfl
  | j :: p => by
    show encI j ++ encP p = (encI j ++ cat p) ++ [true, true]
    rw [enc_end p, app_assoc']

theorem nth_end : forall p : List Ins, nthI p p.length = none
  | [] => rfl
  | _ :: p => nth_end p

theorem rev_rev : forall (a d c : List Bool), revApp (revApp a d) c = revApp d (a ++ c)
  | [], _, _ => rfl
  | b :: a, d, c => rev_rev a (b :: d) c

/-- The jump targets of an instruction. -/
def tgt : Ins -> Nat -> Prop
  | .push _ _, _ => True
  | .pop _ e z w, n => e <= n /\ z <= n /\ w <= n
  | .jmp l, n => l <= n

def WF (p : List Ins) : Prop := forall pc i, nthI p pc = some i -> tgt i p.length

theorem wf_nth : forall (p : List Ins) (pc : Nat) (i : Ins), nthI p pc = some i -> pc + 1 <= p.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ :: p, pc + 1, i, h => Nat.succ_le_succ (wf_nth p pc i h)

theorem wf_next (p : List Ins) (hw : WF p) (pc : Nat) (hpc : pc <= p.length) (o : Option Bool) :
    nextPc (nthI p pc) pc o <= p.length := by
  cases h : nthI p pc with
  | none => exact hpc
  | some i =>
    have ht := hw pc i h
    cases i with
    | push r b => exact wf_nth p pc _ h
    | pop r e z w =>
      cases o with
      | none => exact ht.1
      | some b =>
        cases b with
        | false => exact ht.2.1
        | true => exact ht.2.2
    | jmp l => exact ht

end Found.Pnp2352
#print axioms Found.Pnp2352.beq_symm
#print axioms Found.Pnp2352.push_spec
#print axioms Found.Pnp2352.pop_spec
#print axioms Found.Pnp2352.enc_mid
#print axioms Found.Pnp2352.enc_end
#print axioms Found.Pnp2352.nth_end
#print axioms Found.Pnp2352.rev_rev
#print axioms Found.Pnp2352.tgt
#print axioms Found.Pnp2352.WF
#print axioms Found.Pnp2352.wf_nth
#print axioms Found.Pnp2352.wf_next
