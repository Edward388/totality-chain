/-
  ym/Unimodal — T45, G78m 6f-A′-2f (box → L = ∞): a sequence whose steps change sign at most once (from ≥ 0 to
  ≤ 0), which starts ≥ 0 and is ≥ 0 from some index on, is ≥ 0 everywhere. The abstract form of the argument in
  HeatN0Box (n = 0); for n ≥ 1 it reduces the every-L heat-lr inequality to the L = ∞ one plus the step pattern.
    dn_all    a step ≤ 0 forces all later steps ≤ 0
    le_from   then T (k + d) ≤ T k
    nn_all    the conclusion
  Lean 4 core only, no axioms.
-/
import ym.HeatN0Box

namespace Unimodal

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def step (T : Nat → R) (k : Nat) : R := K.add (T (k + 1)) (K.neg (T k))

theorem dn_all (T : Nat → R) (hs : ∀ k, O.le (step K T k) K.zero → O.le (step K T (k + 1)) K.zero)
    (k : Nat) (h : O.le (step K T k) K.zero) : ∀ m, O.le (step K T (k + m)) K.zero
  | 0 => h
  | m + 1 => hs (k + m) (dn_all T hs k h m)

theorem le_from (T : Nat → R) (k : Nat) (h : ∀ m, O.le (step K T (k + m)) K.zero) : ∀ d, O.le (T (k + d)) (T k)
  | 0 => O.le_refl _
  | d + 1 => by
    have a := O.add_le_add _ _ _ _ (le_from T k h d) (h d)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
    · show T (k + d + 1) = K.add (T (k + d)) (K.add (T (k + d + 1)) (K.neg (T (k + d))))
      generalize T (k + d + 1) = x; generalize T (k + d) = y; lib_ring
    · generalize T k = x; lib_ring

theorem nn_all (T : Nat → R) (h0 : O.le K.zero (T 0))
    (hs : ∀ k, O.le (step K T k) K.zero → O.le (step K T (k + 1)) K.zero)
    (J : Nat) (hJ : ∀ d, O.le K.zero (T (J + d))) : ∀ k, O.le K.zero (T k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    cases O.le_total K.zero (step K T k) with
    | inl hd =>
      have a := O.add_le_add _ _ _ _ ih hd
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
      · lib_ring
      · show K.add (T k) (K.add (T (k + 1)) (K.neg (T k))) = T (k + 1)
        generalize T (k + 1) = x; generalize T k = y; lib_ring
    | inr hd =>
      have hall := dn_all K O T hs k hd
      have h' : ∀ m, O.le (step K T (k + 1 + m)) K.zero := fun m => by
        rw [show k + 1 + m = k + (m + 1) by lib_nat]
        exact hall (m + 1)
      have hle := le_from K O T (k + 1) h' J
      rw [show k + 1 + J = J + (k + 1) by lib_nat] at hle
      exact O.le_trans _ _ _ (hJ (k + 1)) hle

end Unimodal

#print axioms Unimodal.dn_all
#print axioms Unimodal.le_from
#print axioms Unimodal.nn_all
