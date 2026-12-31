/-
  ym/TwBrid — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 68): the path of the constant mode split into the
  straight interpolation between its ends and a fluctuation which vanishes at the ends.
  q_0, ..., q_n is a path, t = 1/n, δ = t (q_n − q_0) the step of the interpolation, f_i = q_i − q_0 − i δ.
    f0, fn   f vanishes at both ends
    en       Σ_{i<m} (q_{i+1} − q_i)² = Σ_{i<m} (f_{i+1} − f_i)² + 2 δ (f_m − f_0) + m δ², for every m and δ
    split    **Σ_{i<n} (q_{i+1} − q_i)² = Σ_{i<n} (f_{i+1} − f_i)² + n δ²**: no mixed term
    dir      the quadratic form of f, with diagonal 2 and links 1, has the determinant m + 1 on m sites
    slow     **if t ≤ c ε and |q_n − q_0|² ≤ ε² D, the interpolation satisfies ym/TwKind.Slow with c² D**
  So with n of the size of the side the background is slow as soon as its ends differ by a multiple of ε, and the fluctuation enters the quadratic form
  without a term which mixes it with the background.  The coupling of f to the other modes is not treated here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwOrig

namespace TwBrid

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwLog (Hr)
open TwAng (sq3)
open TwPiv (C C_s)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the fluctuation -/
def fl (q : Nat → R) (δ : R) (i : Nat) : R := K.add (q i) (K.neg (K.add (q 0) (K.mul (cN K i) δ)))
/-- the square of a step -/
def sp (q : Nat → R) (i : Nat) : R := K.mul (K.add (q (i + 1)) (K.neg (q i))) (K.add (q (i + 1)) (K.neg (q i)))

theorem f0 (q : Nat → R) (δ : R) : fl K q δ 0 = K.zero := by
  show K.add (q 0) (K.neg (K.add (q 0) (K.mul K.zero δ))) = K.zero
  lib_ring

theorem fn (q : Nat → R) (δ t : R) (n : Nat) (ht : K.mul (cN K n) t = K.one) (hδ : δ = K.mul t (K.add (q n) (K.neg (q 0)))) : fl K q δ n = K.zero := by
  unfold fl
  have e : K.mul (cN K n) δ = K.mul (K.mul (cN K n) t) (K.add (q n) (K.neg (q 0))) := by
    rw [hδ]
    generalize cN K n = m
    lib_ring
  rw [e, ht]
  lib_ring

/-- **the energy of the first m steps** -/
theorem en (q : Nat → R) (δ : R) : ∀ m, Hr K (sp K q) m =
    K.add (K.add (Hr K (sp K (fl K q δ)) m) (K.mul (K.mul (tw K) δ) (K.add (fl K q δ m) (K.neg (fl K q δ 0))))) (K.mul (cN K m) (K.mul δ δ))
  | 0 => by
    show K.zero = K.add (K.add K.zero (K.mul (K.mul (tw K) δ) (K.add (fl K q δ 0) (K.neg (fl K q δ 0))))) (K.mul K.zero (K.mul δ δ))
    generalize fl K q δ 0 = a
    generalize tw K = b
    lib_ring
  | m + 1 => by
    show K.add (Hr K (sp K q) m) (sp K q m) = K.add (K.add (K.add (Hr K (sp K (fl K q δ)) m) (sp K (fl K q δ) m)) (K.mul (K.mul (tw K) δ) (K.add (fl K q δ (m + 1)) (K.neg (fl K q δ 0)))))
      (K.mul (K.add K.one (cN K m)) (K.mul δ δ))
    rw [en q δ m]
    have s : fl K q δ (m + 1) = K.add (q (m + 1)) (K.neg (K.add (q 0) (K.mul (K.add K.one (cN K m)) δ))) := rfl
    unfold sp
    rw [s]
    unfold fl
    generalize Hr K (fun i => K.mul (K.add (K.add (q (i + 1)) (K.neg (K.add (q 0) (K.mul (cN K (i + 1)) δ)))) (K.neg (K.add (q i) (K.neg (K.add (q 0) (K.mul (cN K i) δ))))))
      (K.add (K.add (q (i + 1)) (K.neg (K.add (q 0) (K.mul (cN K (i + 1)) δ)))) (K.neg (K.add (q i) (K.neg (K.add (q 0) (K.mul (cN K i) δ))))))) m = h
    generalize cN K m = c
    generalize cN K 0 = c0
    generalize q (m + 1) = a
    generalize q m = b
    generalize q 0 = o
    unfold tw
    lib_ring

/-- **the split of the path** -/
theorem split (q : Nat → R) (δ t : R) (n : Nat) (ht : K.mul (cN K n) t = K.one) (hδ : δ = K.mul t (K.add (q n) (K.neg (q 0)))) :
    Hr K (sp K q) n = K.add (Hr K (sp K (fl K q δ)) n) (K.mul (cN K n) (K.mul δ δ)) := by
  rw [en K q δ n, fn K q δ t n ht hδ, f0]
  generalize Hr K (sp K (fl K q δ)) n = h
  generalize K.mul (cN K n) (K.mul δ δ) = m
  lib_ring

/-- **the determinant of the fluctuation** -/
theorem dir : ∀ m, C K (fun _ => tw K) (fun _ => K.one) m = cN K (m + 1) ∧ C K (fun _ => tw K) (fun _ => K.one) (m + 1) = cN K (m + 2)
  | 0 => ⟨by
      show K.one = K.add K.one K.zero
      lib_ring, by
      show tw K = K.add K.one (K.add K.one K.zero)
      unfold tw
      lib_ring⟩
  | m + 1 => ⟨(dir m).2, by
      rw [C_s, (dir m).1, (dir m).2]
      show K.add (K.mul (tw K) (K.add K.one (cN K (m + 1)))) (K.neg (K.mul K.one (cN K (m + 1)))) = K.add K.one (K.add K.one (cN K (m + 1)))
      generalize cN K (m + 1) = c
      unfold tw
      lib_ring⟩

/-- **the interpolation is slow** -/
theorem slow (a1 a2 a3 t c ε D : R) (t0 : O.le K.zero t) (ht : O.le t (K.mul c ε)) (hD : O.le (sq3 K a1 a2 a3) (K.mul (K.mul ε ε) D)) :
    TwKind.Slow K O ε (K.mul (K.mul c c) D) (sq3 K (K.mul t a1) (K.mul t a2) (K.mul t a3)) := by
  have E0 : O.le K.zero (sq3 K a1 a2 a3) := nn_add K O _ _ (TwistGap.sq0 K O a1) (nn_add K O _ _ (TwistGap.sq0 K O a2) (TwistGap.sq0 K O a3))
  have p := mul2 K O _ _ _ _ (O.mul_nonneg _ _ t0 t0) E0 (mul2 K O _ _ _ _ t0 t0 ht ht) hD
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_))
  · unfold sq3
    lib_ring
  · lib_ring

end TwBrid
#print axioms TwBrid.f0
#print axioms TwBrid.fn
#print axioms TwBrid.en
#print axioms TwBrid.split
#print axioms TwBrid.dir
#print axioms TwBrid.slow
