/-
  ns/BadSplit.lean — T37 G795-P, lemma P5c-h: splitting a step budget into good and bad steps, over an ordered field.
  For a marking s of the steps (s t = true: bad step, CNBadCount.bc s n of them before n) and f ≥ 0:
      split     Σ_{t<n} f_t = Σ_{good} f_t + Σ_{bad} f_t
      bad_le    f_t ≤ M on bad steps  ⇒  Σ_{bad} f_t ≤ #bad · M
      budget_split  Σ_{t<n} f_t ≤ Σ_{good} f_t + #bad · M
  With CNBadCount.bad_count (#bad ≤ E_0/(hνλ)) the bracket budget B of RunBudget reduces to the good steps plus a
  pointwise bound M on bad steps — the pointwise bound is the remaining input (OPEN_LEMMAS_NS.bad_step_palin).

  Lean 4 core plus ns/HighRec, ns/CNBadCount. Proofs by hand.
-/
import ns.HighRec
import ns.CNBadCount

namespace BadSplit
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

variable {R : Type} (K : CRing R) (O : OrdR K)

/-- the good part of f -/
def gg (s : Nat → Bool) (f : Nat → R) (t : Nat) : R := cond (s t) K.zero (f t)
/-- the bad part of f -/
def gm (s : Nat → Bool) (f : Nat → R) (t : Nat) : R := cond (s t) (f t) K.zero

theorem gm_true (s : Nat → Bool) (f : Nat → R) (t : Nat) (h : s t = true) : gm K s f t = f t := by
  unfold gm; rw [h] <;> rfl

theorem gm_false (s : Nat → Bool) (f : Nat → R) (t : Nat) (h : s t = false) : gm K s f t = K.zero := by
  unfold gm; rw [h] <;> rfl

theorem gg_true (s : Nat → Bool) (f : Nat → R) (t : Nat) (h : s t = true) : gg K s f t = K.zero := by
  unfold gg; rw [h] <;> rfl

theorem gg_false (s : Nat → Bool) (f : Nat → R) (t : Nat) (h : s t = false) : gg K s f t = f t := by
  unfold gg; rw [h] <;> rfl

theorem pt (s : Nat → Bool) (f : Nat → R) (t : Nat) : K.add (gg K s f t) (gm K s f t) = f t := by
  cases hs : s t with
  | true => rw [gg_true K s f t hs, gm_true K s f t hs]; lib_ring
  | false => rw [gg_false K s f t hs, gm_false K s f t hs]; lib_ring

theorem split (s : Nat → Bool) (f : Nat → R) : ∀ n,
    HighRec.gsum K f n = K.add (HighRec.gsum K (gg K s f) n) (HighRec.gsum K (gm K s f) n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (HighRec.gsum K f n) (f n)
      = K.add (K.add (HighRec.gsum K (gg K s f) n) (gg K s f n)) (K.add (HighRec.gsum K (gm K s f) n) (gm K s f n))
    rw [split s f n, ← pt K s f n]
    lib_ring

theorem bc_true (s : Nat → Bool) (n : Nat) (h : s n = true) :
    CNBadCount.bc s (n + 1) = CNBadCount.bc s n + 1 := by
  show CNBadCount.bc s n + cond (s n) 1 0 = CNBadCount.bc s n + 1
  rw [h] <;> rfl

theorem bc_false (s : Nat → Bool) (n : Nat) (h : s n = false) :
    CNBadCount.bc s (n + 1) = CNBadCount.bc s n := by
  show CNBadCount.bc s n + cond (s n) 1 0 = CNBadCount.bc s n
  rw [h] <;> rfl

theorem bad_le (s : Nat → Bool) (f : Nat → R) (M : R) (hb : ∀ t, s t = true → Le K O.toCone (f t) M) :
    ∀ n, Le K O.toCone (HighRec.gsum K (gm K s f) n) (K.mul (castN K (CNBadCount.bc s n)) M)
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero M; lib_ring⟩
  | n + 1 => by
    have ih := bad_le s f M hb n
    show Le K O.toCone (K.add (HighRec.gsum K (gm K s f) n) (gm K s f n)) (K.mul (castN K (CNBadCount.bc s (n + 1))) M)
    cases hs : s n with
    | true =>
      rw [gm_true K s f n hs, bc_true s n hs]
      refine le_trans' K O.toCone _ _ _ (Riccati.le_add K O.toCone _ _ _ _ ih (hb n hs)) ⟨K.zero, O.nn_zero, ?_⟩
      show K.add (K.add (K.mul (castN K (CNBadCount.bc s n)) M) M) K.zero
        = K.mul (K.add K.one (castN K (CNBadCount.bc s n))) M
      lib_ring
    | false =>
      rw [gm_false K s f n hs, bc_false s n hs]
      obtain ⟨d, hd, ed⟩ := ih
      refine ⟨d, hd, ?_⟩
      rw [← ed]
      lib_ring

/-- **Σ f ≤ Σ_good f + #bad · M** -/
theorem budget_split (s : Nat → Bool) (f : Nat → R) (M : R) (hb : ∀ t, s t = true → Le K O.toCone (f t) M)
    (n : Nat) :
    Le K O.toCone (HighRec.gsum K f n)
      (K.add (HighRec.gsum K (gg K s f) n) (K.mul (castN K (CNBadCount.bc s n)) M)) := by
  rw [split K s f n]
  exact Riccati.le_add K O.toCone _ _ _ _ (le_refl' K O.toCone _) (bad_le K O s f M hb n)

end BadSplit

#print axioms BadSplit.gm_true
#print axioms BadSplit.gm_false
#print axioms BadSplit.gg_true
#print axioms BadSplit.gg_false
#print axioms BadSplit.pt
#print axioms BadSplit.split
#print axioms BadSplit.bc_true
#print axioms BadSplit.bc_false
#print axioms BadSplit.bad_le
#print axioms BadSplit.budget_split
