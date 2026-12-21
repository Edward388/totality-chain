/-
  lib/acc/AccEwPrune.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5i: SYM∘AND circuits on inputs of
  Hamming weight at most D. An AND gate given by a mask m (positive literals) can be true at x only if wt m ≤ wt x, so
  on inputs of weight ≤ D every AND gate of mask weight > D is false and can be dropped: the number of true AND gates
  (the input of the SYM gate) equals that of the pruned list, whose gates have degree ≤ D.
    wt, andM, and_wt       weight, the AND of a mask, andM m x = true ⇒ wt m ≤ wt x
    cntA, prune, prune_eq  wt x ≤ D ⇒ #true ANDs of Ms at x = #true ANDs of (prune D Ms) at x
    prune_deg              every mask of prune D Ms has weight ≤ D
    sym_prune              any SYM gate value agrees on low-weight inputs
  So on the low-weight words lw ell D a SYM∘AND circuit is exactly a symmetric function of a degree-D count, with no
  approximation error (the A5g block concerns exactly these words).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwProb2

namespace LibAccEwPrune

def bw : Bool → Nat
  | true => 1
  | false => 0

/-- Hamming weight. -/
def wt : List Bool → Nat
  | [] => 0
  | b :: l => bw b + wt l

/-- the AND of the positions selected by the mask m. -/
def andM : List Bool → List Bool → Bool
  | [], _ => true
  | b :: ms, [] => (!b) && andM ms []
  | b :: ms, a :: xs => ((!b) || a) && andM ms xs

theorem and_wt : ∀ m x : List Bool, andM m x = true → wt m ≤ wt x
  | [], _, _ => Nat.zero_le _
  | b :: ms, [], h => by
    have h' : ((!b) && andM ms []) = true := h
    cases b with
    | true => exact Bool.noConfusion h'
    | false =>
      show 0 + wt ms ≤ 0
      rw [Nat.zero_add]; exact and_wt ms [] h'
  | b :: ms, a :: xs, h => by
    have h' : (((!b) || a) && andM ms xs) = true := h
    show bw b + wt ms ≤ bw a + wt xs
    cases b with
    | false =>
      have ih := and_wt ms xs h'
      show 0 + wt ms ≤ bw a + wt xs
      rw [Nat.zero_add]
      cases a
      · show wt ms ≤ 0 + wt xs; rw [Nat.zero_add]; exact ih
      · exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      cases a with
      | false => exact Bool.noConfusion h'
      | true => exact Nat.add_le_add_left (and_wt ms xs h') 1

/-- number of true AND gates. -/
def cntA (x : List Bool) : List (List Bool) → Nat
  | [] => 0
  | m :: Ms => bw (andM m x) + cntA x Ms

/-- drop the gates of mask weight > D. -/
def prune (D : Nat) : List (List Bool) → List (List Bool)
  | [] => []
  | m :: Ms => match Nat.decLe (wt m) D with
    | isTrue _ => m :: prune D Ms
    | isFalse _ => prune D Ms

theorem prune_eq (D : Nat) (x : List Bool) (hx : wt x ≤ D) : ∀ Ms, cntA x Ms = cntA x (prune D Ms)
  | [] => rfl
  | m :: Ms => by
    unfold prune
    cases hd : Nat.decLe (wt m) D with
    | isTrue _ =>
      show _ + cntA x Ms = _ + cntA x (prune D Ms)
      rw [prune_eq D x hx Ms]
    | isFalse hn =>
      show bw (andM m x) + cntA x Ms = cntA x (prune D Ms)
      cases ha : andM m x with
      | true => exact absurd (Nat.le_trans (and_wt m x ha) hx) hn
      | false => show 0 + cntA x Ms = _; rw [Nat.zero_add, prune_eq D x hx Ms]

/-- every mask has weight at most D. -/
def AllW (D : Nat) : List (List Bool) → Prop
  | [] => True
  | m :: Ms => wt m ≤ D ∧ AllW D Ms

theorem prune_deg (D : Nat) : ∀ Ms, AllW D (prune D Ms)
  | [] => trivial
  | m :: Ms => by
    unfold prune
    cases hd : Nat.decLe (wt m) D with
    | isTrue h => exact ⟨h, prune_deg D Ms⟩
    | isFalse _ => exact prune_deg D Ms

/-- **Any SYM gate agrees on low-weight inputs after pruning.** -/
theorem sym_prune (S : Nat → Bool) (D : Nat) (x : List Bool) (hx : wt x ≤ D) (Ms : List (List Bool)) :
    S (cntA x Ms) = S (cntA x (prune D Ms)) := by rw [prune_eq D x hx Ms]

end LibAccEwPrune

#print axioms LibAccEwPrune.and_wt
#print axioms LibAccEwPrune.prune_eq
#print axioms LibAccEwPrune.prune_deg
#print axioms LibAccEwPrune.sym_prune
