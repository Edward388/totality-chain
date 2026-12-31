/-
  lib/acc/AccCompSup.lean — T46 shared library (P vs NP cell 5' round 1731, route (c1) of round 1730).
  Composite support of a two-layer circuit: the composite weight wc i t = sum_j w2 i j * w1 j t is nonzero exactly
  when some lower gate j read by upper gate i reads input t (wc_ne). The value of upper gate i depends only on the
  inputs in this support (comp_supp). Since wc is just another weight matrix, LibAccFlatGate.flat_layer applies to
  it verbatim: after the greedy free set of the composite supports, every upper gate reaches at most one free input
  (comp_flat), and is then a function of that one input once the rest is fixed (comp_gate). No pruning is needed.
    wc, gs_term, mul_ne0, wc_ne, lay_supp, comp_supp, comp_flat, comp_gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFlatGate

namespace LibAccCompSup
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5SplitG (layG)
open LibAccSmallLayer (chosenL)
open LibAccFlatGate (supL memB flat_layer)

/-- composite weight of upper gate i on input t. -/
def wc (R2 : Nat) (w1 w2 : Nat → Nat → Nat) (i t : Nat) : Nat := gsum (fun j => w2 i j * w1 j t) R2

theorem gs_term (f : Nat → Nat) (j : Nat) : ∀ R, j < R → f j ≤ gsum f R
  | 0, h => absurd h (Nat.not_lt_zero j)
  | R + 1, h => by
    show f j ≤ gsum f R + f R
    cases Nat.lt_or_ge j R with
    | inl hl => exact Nat.le_trans (gs_term f j R hl) (Nat.le_add_right _ _)
    | inr hg =>
      have e : j = R := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact Nat.le_add_left _ _

theorem mul_ne0 (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a with
  | zero => exact absurd rfl ha
  | succ a =>
    cases b with
    | zero => exact absurd rfl hb
    | succ b =>
      show (a + 1) * (b + 1) ≠ 0
      rw [Nat.mul_succ]
      exact fun h => Nat.noConfusion h

/-- **wc_ne**: an input read by a lower gate that the upper gate reads is in the composite support. -/
theorem wc_ne (R2 : Nat) (w1 w2 : Nat → Nat → Nat) (i j t : Nat) (hj : j < R2) (h2 : w2 i j ≠ 0) (h1 : w1 j t ≠ 0) :
    wc R2 w1 w2 i t ≠ 0 := fun e =>
  mul_ne0 _ _ h2 h1 (Nat.le_antisymm (by rw [← e]; exact gs_term (fun j => w2 i j * w1 j t) j R2 hj) (Nat.zero_le _))

/-- a gate depends only on its support. -/
theorem lay_supp (R : Nat) (w h : Nat → Nat → Nat) (v v' : Nat → Nat) (i : Nat)
    (hs : ∀ t, t < R → w i t ≠ 0 → v t = v' t) : layG R w h v i = layG R w h v' i := by
  show h i (gsum (fun t => w i t * v t) R) = h i (gsum (fun t => w i t * v' t) R)
  rw [gsum_congr (fun t => w i t * v t) (fun t => w i t * v' t) R (fun t ht => ?_)]
  cases Nat.decEq (w i t) 0 with
  | isTrue h0 => show w i t * v t = w i t * v' t; rw [h0, Nat.zero_mul, Nat.zero_mul]
  | isFalse h0 => show w i t * v t = w i t * v' t; rw [hs t ht h0]

/-- **comp_supp**: the upper gate depends only on its composite support. -/
theorem comp_supp (R1 R2 : Nat) (w1 h1 w2 h2 : Nat → Nat → Nat) (v v' : Nat → Nat) (i : Nat)
    (hs : ∀ t, t < R1 → wc R2 w1 w2 i t ≠ 0 → v t = v' t) :
    layG R2 w2 h2 (layG R1 w1 h1 v) i = layG R2 w2 h2 (layG R1 w1 h1 v') i :=
  lay_supp R2 w2 h2 _ _ i (fun j hj h2j =>
    lay_supp R1 w1 h1 v v' j (fun t ht h1t => hs t ht (wc_ne R2 w1 w2 i j t hj h2j h1t)))

/-- **comp_flat**: after the greedy free set of the composite supports, an upper gate reaches one free input. -/
theorem comp_flat (R1 R2 : Nat) (w1 w2 : Nat → Nat → Nat) (K n T i : Nat) (hi : i < K) (t1 t2 : Nat)
    (ht1 : t1 < R1) (ht2 : t2 < R1) (c1 : wc R2 w1 w2 i t1 ≠ 0) (c2 : wc R2 w1 w2 i t2 ≠ 0)
    (f1 : memB t1 (chosenL (supL R1 (wc R2 w1 w2) K) n T n) = true)
    (f2 : memB t2 (chosenL (supL R1 (wc R2 w1 w2) K) n T n) = true) : t1 = t2 :=
  flat_layer R1 (wc R2 w1 w2) K n T i hi t1 t2 ht1 ht2 c1 c2 f1 f2

/-- **comp_gate**: such an upper gate is a function of its one free input once the other inputs are fixed. -/
theorem comp_gate (R1 R2 : Nat) (w1 h1 w2 h2 : Nat → Nat → Nat) (i u : Nat) (fr : Nat → Bool) (v v' : Nat → Nat)
    (hone : ∀ t, t < R1 → wc R2 w1 w2 i t ≠ 0 → fr t = true → t = u)
    (hoff : ∀ t, t < R1 → fr t = false → v t = v' t) (hu : v u = v' u) :
    layG R2 w2 h2 (layG R1 w1 h1 v) i = layG R2 w2 h2 (layG R1 w1 h1 v') i :=
  comp_supp R1 R2 w1 h1 w2 h2 v v' i (fun t ht hc => by
    cases e : fr t with
    | true => rw [hone t ht hc e, hu]
    | false => exact hoff t ht e)

end LibAccCompSup

#print axioms LibAccCompSup.gs_term
#print axioms LibAccCompSup.mul_ne0
#print axioms LibAccCompSup.wc_ne
#print axioms LibAccCompSup.lay_supp
#print axioms LibAccCompSup.comp_supp
#print axioms LibAccCompSup.comp_flat
#print axioms LibAccCompSup.comp_gate
