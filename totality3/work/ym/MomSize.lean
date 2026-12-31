/-
  ym/MomSize — T45, CL1-b3 (Band0, region of BandP, step 47m-10o): the size of the term which is left by the exchange of the ends.
  u_0 = 0, u_1 = 1, u_(t+2) = C u_(t+1) - u_t, with κ (C - 2) = 2 μ, is the classical solution of ym/QuadSwap from 0.
    el       h_t = δ v u_t solves the classical equation El
    hT       with v u_T = 1 it goes from 0 to δ in T steps
    p0       **its momentum at the first time is - 2 κ δ v**
    grow     if λ + r ≤ C with r λ = 1, λ ≥ 0, r ≥ 0, then λ u_t ≤ u_(t+1)
    size     **so v λ^n ≤ 1 for T = n + 1**: the term is exponentially small in the number of the steps times the frequency
    lin      for C ≥ 2 the solution grows at least linearly, u_t ≥ t, and v T ≤ 1: this is all that is left for the modes of low frequency
  Every ordered commutative ring; the inverses are hypotheses.  One mode of a quadratic action.  Lean 4 core only, no axioms.
-/
import ym.QuadSwap

namespace MomSize

open YMChain UVRec
open SU2Char (cN)
open QuadSwap (sb p El)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (C : R)

/-- the classical solution from 0 -/
def u : Nat → R
  | 0 => K.zero
  | 1 => K.one
  | t + 2 => sb K (K.mul C (u (t + 1))) (u t)

theorem u_s (t : Nat) : u K C (t + 2) = sb K (K.mul C (u K C (t + 1))) (u K C t) := rfl

def pw (lam : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul lam (pw lam n)

variable (κ μ δ v : R)

/-- the shift -/
def h (t : Nat) : R := K.mul (K.mul δ v) (u K C t)

/-- **the classical equation** -/
theorem el (hC : K.mul κ (sb K C (K.add K.one K.one)) = K.add μ μ) : El K κ μ (h K C δ v) := fun t => by
  unfold h
  rw [u_s]
  generalize u K C (t + 1) = x1
  generalize u K C t = x2
  refine Eq.trans (b := K.mul (K.mul (K.mul δ v) x1) (K.add (K.add μ μ) (K.neg (K.mul κ (sb K C (K.add K.one K.one)))))) ?_ ?_
  · unfold sb
    lib_ring
  · rw [hC]
    lib_ring

theorem h0 : h K C δ v 0 = K.zero := by
  show K.mul (K.mul δ v) K.zero = K.zero
  lib_ring

theorem hT (T : Nat) (hv : K.mul v (u K C T) = K.one) : h K C δ v T = δ := by
  unfold h
  rw [K.mul_assoc, hv]
  lib_ring

/-- **the momentum at the first time** -/
theorem p0 : p K κ μ (h K C δ v) 0 = K.neg (K.add (K.mul κ (K.mul δ v)) (K.mul κ (K.mul δ v))) := by
  show K.add (K.add (K.mul κ (K.add (K.mul (K.mul δ v) K.zero) (K.neg (K.mul (K.mul δ v) K.one)))) (K.mul μ (K.mul (K.mul δ v) K.zero)))
    (K.add (K.mul κ (K.add (K.mul (K.mul δ v) K.zero) (K.neg (K.mul (K.mul δ v) K.one)))) (K.mul μ (K.mul (K.mul δ v) K.zero))) = _
  lib_ring

/-! ## the growth -/

/-- **the growth** -/
theorem grow (h1 : O.le K.zero K.one) (lam r : R) (l0 : O.le K.zero lam) (r0 : O.le K.zero r) (hr : K.mul r lam = K.one) (hl : O.le (K.add lam r) C) :
    ∀ t, O.le (K.mul lam (u K C t)) (u K C (t + 1)) ∧ O.le K.zero (u K C (t + 1))
  | 0 => ⟨of_cert K O _ _ _ h1 (by
      show K.add K.one (K.neg (K.mul lam K.zero)) = K.one
      lib_ring), h1⟩
  | t + 1 => by
    have i := grow h1 lam r l0 r0 hr hl t
    have a : O.le (K.mul lam (u K C (t + 1))) (u K C (t + 2)) := by
      rw [u_s]
      refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hl) i.2) (O.mul_nonneg _ _ r0 (to_sub K O _ _ i.1))) ?_
      refine Eq.trans (b := K.add (sb K (K.mul C (u K C (t + 1))) (K.mul (K.mul r lam) (u K C t))) (K.neg (K.mul lam (u K C (t + 1))))) ?_ ?_
      · rw [hr, K.one_mul]
      · unfold sb
        generalize u K C (t + 1) = x1
        generalize u K C t = x2
        lib_ring
    exact ⟨a, O.le_trans _ _ _ (O.mul_nonneg _ _ l0 i.2) a⟩

theorem pw_le (h1 : O.le K.zero K.one) (lam r : R) (l0 : O.le K.zero lam) (r0 : O.le K.zero r) (hr : K.mul r lam = K.one) (hl : O.le (K.add lam r) C) :
    ∀ n, O.le (pw K lam n) (u K C (n + 1))
  | 0 => O.le_refl _
  | n + 1 => by
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ l0 (to_sub K O _ _ (pw_le h1 lam r l0 r0 hr hl n))) ?_) (grow K O C h1 lam r l0 r0 hr hl (n + 1)).1
    show K.add (K.mul lam (u K C (n + 1))) (K.neg (K.mul lam (pw K lam n))) = _
    generalize u K C (n + 1) = x1
    generalize pw K lam n = x2
    lib_ring

/-- **the term is exponentially small** -/
theorem size (h1 : O.le K.zero K.one) (lam r : R) (l0 : O.le K.zero lam) (r0 : O.le K.zero r) (hr : K.mul r lam = K.one) (hl : O.le (K.add lam r) C) (n : Nat)
    (v0 : O.le K.zero v) (hv : K.mul v (u K C (n + 1)) = K.one) : O.le (K.mul v (pw K lam n)) K.one := by
  have a := O.mul_nonneg _ _ v0 (to_sub K O _ _ (pw_le K O C h1 lam r l0 r0 hr hl n))
  refine of_cert K O _ _ _ a ?_
  rw [← hv]
  generalize u K C (n + 1) = x1
  generalize pw K lam n = x2
  lib_ring

/-- the linear growth -/
theorem lin1 (h1 : O.le K.zero K.one) (hC : O.le (K.add K.one K.one) C) : ∀ t, O.le (K.add K.one (u K C t)) (u K C (t + 1)) ∧ O.le K.zero (u K C t)
  | 0 => ⟨of_cert K O _ _ _ (O.le_refl K.zero) (by
      show K.add K.one (K.neg (K.add K.one K.zero)) = K.zero
      lib_ring), O.le_refl _⟩
  | t + 1 => by
    have i := lin1 h1 hC t
    have b : O.le K.zero (u K C (t + 1)) := O.le_trans _ _ _ (nn_add K O _ _ h1 i.2) i.1
    refine ⟨?_, b⟩
    rw [u_s]
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hC) b) (to_sub K O _ _ i.1)) ?_
    unfold sb
    generalize u K C (t + 1) = x1
    generalize u K C t = x2
    lib_ring

theorem lin2 (h1 : O.le K.zero K.one) (hC : O.le (K.add K.one K.one) C) : ∀ t, O.le (cN K t) (u K C t)
  | 0 => O.le_refl _
  | t + 1 => by
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ (lin2 h1 hC t)) ?_) (lin1 K O C h1 hC t).1
    show K.add (K.add K.one (u K C t)) (K.neg (K.add K.one (cN K t))) = _
    generalize u K C t = x1
    generalize cN K t = x2
    lib_ring

/-- **the bound for low frequencies** -/
theorem lin (h1 : O.le K.zero K.one) (hC : O.le (K.add K.one K.one) C) (T : Nat) (v0 : O.le K.zero v) (hv : K.mul v (u K C T) = K.one) : O.le (K.mul v (cN K T)) K.one := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ v0 (to_sub K O _ _ (lin2 K O C h1 hC T))) ?_
  rw [← hv]
  generalize u K C T = x1
  generalize cN K T = x2
  lib_ring

end MomSize
#print axioms MomSize.u_s
#print axioms MomSize.el
#print axioms MomSize.h0
#print axioms MomSize.hT
#print axioms MomSize.p0
#print axioms MomSize.grow
#print axioms MomSize.pw_le
#print axioms MomSize.size
#print axioms MomSize.lin1
#print axioms MomSize.lin2
#print axioms MomSize.lin
