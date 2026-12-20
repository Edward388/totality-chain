/-
  lib/acc/AccSmallBias.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds of window 5, step 2):
  the small-bias count over a field of order p^(e+1). R a commutative ring with decidable equality, no zero divisors,
  1 ≠ 0 and characteristic p = k + 1; els a duplicate-free list. For a nonzero polynomial f (normal form, length
  deg f + 1), the number of seed pairs (x, y) in els × els with Tr(y · f(x)) = 0 satisfies
      #bad + |els| ≤ (deg f + 1) · |els| + |els| · p^e,
  since f has at most deg f roots (LibPtRootBound) and for f(x) = z ≠ 0 the map y ↦ y z is injective onto elements of
  trace 0, of which there are at most p^e (LibTrPRoots).
    trZ, fiber_bound            #{y ∈ els : Tr(y z) = 0} ≤ p^e for z ≠ 0
    sumS, sum_split             Σ_x over a list, split at the roots
    small_bias                  #bad (x, y) + |els| ≤ |f| · |els| + |els| · p^e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFq
import lib.TrPRoots
import lib.Distinct

namespace LibAccSmallBias
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibASFrob LibDist

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)
  (hK : NoZD K) (h10 : K.one ≠ K.zero)

/-- y has Tr(y z) = 0 (trace of degree e + 1). -/
def trZ (e : Nat) (z : R) (y : R) : Bool := decide (trc K k (K.mul y z) (e + 1) = K.zero)

omit [DecidableEq R] in
include hK in
theorem mul_inj (z : R) (hz : z ≠ K.zero) (y y' : R) (h : K.mul y z = K.mul y' z) : y = y' := by
  have h1 : K.mul (sub K y y') z = K.zero := by
    rw [show K.mul (sub K y y') z = sub K (K.mul y z) (K.mul y' z) by lib_ring, h]; lib_ring
  cases hK _ _ h1 with
  | inl h2 =>
    rw [show y = K.add (sub K y y') y' by lib_ring, h2]; lib_ring
  | inr h2 => exact absurd h2 hz

include hp hc hK h10 in
/-- **One fiber:** at most p^e elements y with Tr(y z) = 0. -/
theorem fiber_bound (k' : Nat) (hk : k = k' + 1) (e : Nat) (z : R) (hz : z ≠ K.zero) (els : List R) (hd : Dist els) :
    (filt (trZ K k e z) els).length ≤ (k + 1) ^ e := by
  have hD : Dist ((filt (trZ K k e z) els).map (fun y => K.mul y z)) :=
    dist_map _ _ (dist_filt _ hd) (fun y y' _ _ h => mul_inj K hK z hz y y' h)
  have hb := LibTrPRoots.trace_roots_bound K k hp hc hK h10 k' hk e _ hD (fun a ha => by
    obtain ⟨y, hy, rfl⟩ := mem_map' ha
    exact of_decide_eq_true (mem_filt hy).2)
  rw [len_map''] at hb
  exact hb

/-- Σ over a list. -/
def sumS {A : Type} (S : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => S a + sumS S l

theorem sum_split {A : Type} (S : A → Nat) (rt : A → Bool) (E P : Nat)
    (h1 : ∀ a, rt a = true → S a ≤ E) (h2 : ∀ a, rt a = false → S a ≤ P) :
    ∀ l : List A, sumS S l ≤ (filt rt l).length * E + l.length * P
  | [] => Nat.zero_le _
  | a :: l => by
    have ih := sum_split S rt E P h1 h2 l
    show S a + sumS S l ≤ (cond (rt a) (a :: filt rt l) (filt rt l)).length * E + (l.length + 1) * P
    cases hr : rt a with
    | true =>
      show S a + sumS S l ≤ ((filt rt l).length + 1) * E + (l.length + 1) * P
      have := Nat.add_le_add (h1 a hr) ih
      generalize (filt rt l).length = u at this ⊢; generalize l.length = w at this ⊢
      generalize S a = s at this ⊢; generalize sumS S l = t at this ⊢
      refine Nat.le_trans this ?_
      have e : (u + 1) * E + (w + 1) * P = E + (u * E + w * P) + P := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    | false =>
      show S a + sumS S l ≤ (filt rt l).length * E + (l.length + 1) * P
      have := Nat.add_le_add (h2 a hr) ih
      generalize (filt rt l).length = u at this ⊢; generalize l.length = w at this ⊢
      generalize S a = s at this ⊢; generalize sumS S l = t at this ⊢
      refine Nat.le_trans this ?_
      have e : u * E + (w + 1) * P = P + (u * E + w * P) := by lib_nat
      rw [e]; exact Nat.le_refl _

/-- x is a root of f. -/
def rootB (f : Pt K) (x : R) : Bool := decide (evP K x f = K.zero)

include hp hc hK h10 in
/-- **Small bias:** Σ_(x ∈ els) #{y ∈ els : Tr(y f(x)) = 0} + |els| ≤ |f| · |els| + |els| · p^e. -/
theorem small_bias (k' : Nat) (hk : k = k' + 1) (e : Nat) (f : Pt K) (hf : f ≠ (polyR K).zero)
    (els : List R) (hd : Dist els) :
    sumS (fun x => (filt (trZ K k e (evP K x f)) els).length) els + els.length ≤
      f.1.length * els.length + els.length * (k + 1) ^ e := by
  have hs := sum_split (fun x => (filt (trZ K k e (evP K x f)) els).length) (rootB K f) els.length ((k + 1) ^ e)
    (fun _ _ => len_filt_le _ _)
    (fun x hx => fiber_bound K k hp hc hK h10 k' hk e _ (fun h0 => by
      have : rootB K f x = true := decide_eq_true h0
      rw [hx] at this; exact Bool.noConfusion this) els hd) els
  have hr := LibPtRootBound.root_bound K hK h10 f hf (filt (rootB K f) els) (dist_filt _ hd)
    (fun a ha => of_decide_eq_true (mem_filt ha).2)
  have h3 := Nat.add_le_add_right hs els.length
  refine Nat.le_trans h3 ?_
  have h4 : ((filt (rootB K f) els).length + 1) * els.length ≤ f.1.length * els.length := Nat.mul_le_mul_right _ hr
  generalize (filt (rootB K f) els).length = u at h4 ⊢
  generalize f.1.length = F at h4 ⊢
  generalize els.length = n at h4 ⊢
  have e2 : u * n + n * (k + 1) ^ e + n = (u + 1) * n + n * (k + 1) ^ e := by
    generalize (k + 1) ^ e = Q; lib_nat
  rw [e2]
  exact Nat.add_le_add_right h4 _

end LibAccSmallBias

#print axioms LibAccSmallBias.mul_inj
#print axioms LibAccSmallBias.fiber_bound
#print axioms LibAccSmallBias.sum_split
#print axioms LibAccSmallBias.small_bias
