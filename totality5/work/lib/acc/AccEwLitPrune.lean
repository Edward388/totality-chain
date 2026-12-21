/-
  lib/acc/AccEwLitPrune.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5j: AND gates with negated
  literals on a shifted low-weight set r ⊕ lw. A gate is a list g of Option Bool (none: position unused, some s: the
  input bit must equal s). At x = r ⊕ w the gate can be true only if w has a 1 at every used position where s ≠ r_i,
  so the requirement weight wt (req g r) is at most wt w; on r ⊕ (words of weight ≤ D) every gate of requirement
  weight > D is false and can be dropped (prune relative to r).
    andO, req, and_req        gate value, requirement vector, andO g (r ⊕ w) = true ⇒ wt (req g r) ≤ wt w
    cntO, pruneR, pruneR_eq   wt w ≤ D ⇒ #true gates at r ⊕ w = #true gates of pruneR D r Gs at r ⊕ w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwThr

namespace LibAccEwLitPrune
open LibAccEwShift LibAccEwPrune

def lit : Option Bool → Bool → Bool
  | none, _ => true
  | some s, b => !xor b s

def reqB : Option Bool → Bool → Bool
  | none, _ => false
  | some s, c => xor s c

def andO : List (Option Bool) → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => true
  | o :: g, b :: x => lit o b && andO g x

def req : List (Option Bool) → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | o :: g, c :: r => reqB o c :: req g r

theorem and_req : ∀ (g : List (Option Bool)) (r w : List Bool), r.length = w.length →
    andO g (xorW r w) = true → wt (req g r) ≤ wt w
  | [], _, _, _, _ => Nat.zero_le _
  | _ :: _, [], _, _, _ => Nat.zero_le _
  | _ :: _, _ :: _, [], h, _ => Nat.noConfusion h
  | o :: g, c :: r, b :: w, h, ha => by
    have hl : r.length = w.length := Nat.succ.inj h
    have ha' : (lit o (xor c b) && andO g (xorW r w)) = true := ha
    have ih : andO g (xorW r w) = true → wt (req g r) ≤ wt w := and_req g r w hl
    show bw (reqB o c) + wt (req g r) ≤ bw b + wt w
    cases o with
    | none =>
      have hr : andO g (xorW r w) = true := by revert ha'; cases andO g (xorW r w) <;> intro t; exact Bool.noConfusion t; rfl
      show 0 + wt (req g r) ≤ bw b + wt w
      rw [Nat.zero_add]; exact Nat.le_trans (ih hr) (Nat.le_add_left _ _)
    | some s =>
      have ha2 : ((!xor (xor c b) s) && andO g (xorW r w)) = true := ha'
      cases hq : andO g (xorW r w) with
      | false => rw [hq, Bool.and_false] at ha2; exact Bool.noConfusion ha2
      | true =>
        have h2 := ih hq
        rw [hq, Bool.and_true] at ha2
        cases s <;> cases c <;> cases b
        all_goals first
          | exact absurd ha2 (by decide)
          | exact Nat.add_le_add_left h2 _
          | (show 0 + wt (req g r) ≤ 1 + wt w; rw [Nat.zero_add]; exact Nat.le_trans h2 (Nat.le_add_left _ _))

def cntO (x : List Bool) : List (List (Option Bool)) → Nat
  | [] => 0
  | g :: Gs => bw (andO g x) + cntO x Gs

def pruneR (D : Nat) (r : List Bool) : List (List (Option Bool)) → List (List (Option Bool))
  | [] => []
  | g :: Gs => match Nat.decLe (wt (req g r)) D with
    | isTrue _ => g :: pruneR D r Gs
    | isFalse _ => pruneR D r Gs

/-- **Pruning relative to the shift.** -/
theorem pruneR_eq (D : Nat) (r w : List Bool) (hl : r.length = w.length) (hw : wt w ≤ D) :
    ∀ Gs, cntO (xorW r w) Gs = cntO (xorW r w) (pruneR D r Gs)
  | [] => rfl
  | g :: Gs => by
    unfold pruneR
    cases hd : Nat.decLe (wt (req g r)) D with
    | isTrue _ =>
      show _ + cntO (xorW r w) Gs = _ + cntO (xorW r w) (pruneR D r Gs)
      rw [pruneR_eq D r w hl hw Gs]
    | isFalse hn =>
      show bw (andO g (xorW r w)) + cntO (xorW r w) Gs = cntO (xorW r w) (pruneR D r Gs)
      cases ha : andO g (xorW r w) with
      | true => exact absurd (Nat.le_trans (and_req g r w hl ha) hw) hn
      | false => show 0 + cntO (xorW r w) Gs = _; rw [Nat.zero_add, pruneR_eq D r w hl hw Gs]

end LibAccEwLitPrune

#print axioms LibAccEwLitPrune.and_req
#print axioms LibAccEwLitPrune.pruneR_eq
