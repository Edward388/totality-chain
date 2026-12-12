/-
  lib/PolyCont.lean — T46 shared library: polynomials are continuous over an ordered field (K, P, F), 1 ≠ 0,
  with explicit bounds on bounded sets (no limits needed).
    ev_bound                |y| ≤ M ⇒ |f(y)| ≤ B   (B from the coefficients and M)
    ev_lip                  |x|, |y| ≤ M, |x − y| ≤ d ⇒ |f(x) − f(y)| ≤ L d   (Lipschitz on [−M, M])
    ev_ed                   f is ε-δ continuous at every point (MetricTop.kSp): continuous for the metric topology
    ev_cont                 LibTopo.Cont (mtop kSp) (mtop kSp) (ev f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MetricTop
import lib.Poly

namespace LibPolyCont
open DetChain LibRing LibCS LibGron LibCauchy LibPoly LibMetricTop

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
/-- **Polynomials are bounded on bounded sets.** -/
theorem ev_bound (M : R) (hM : P.nn M) : ∀ f : List R, ∃ B, P.nn B ∧ ∀ y, Close K P M y K.zero → Close K P B (ev K f y) K.zero
  | [] => ⟨K.zero, P.nn_zero, fun _ _ => close_refl K P P.nn_zero K.zero⟩
  | c :: f => by
    obtain ⟨B, hB, hb⟩ := ev_bound M hM f
    obtain ⟨Bc, hBc, hc⟩ := abs_bound K P F c
    refine ⟨K.add Bc (K.mul M B), P.nn_add _ _ hBc (P.nn_mul _ _ hM hB), fun y hy => ?_⟩
    have t := close_add K P hc (close_mul K P F h10 hy (hb y hy))
    have z : K.add K.zero K.zero = K.zero := by lib_ring
    rw [z] at t
    exact t

include F h10 in
/-- **Polynomials are Lipschitz on bounded sets.** -/
theorem ev_lip (M : R) (hM : P.nn M) : ∀ f : List R, ∃ L, P.nn L ∧ ∀ x y d, P.nn d →
    Close K P M x K.zero → Close K P M y K.zero → Close K P d x y → Close K P (K.mul L d) (ev K f x) (ev K f y)
  | [] => ⟨K.zero, P.nn_zero, fun _ _ d _ _ _ _ => by
    have c := close_refl K P (P.nn_zero) K.zero
    have z : K.mul K.zero d = K.zero := by lib_ring
    rw [z]; exact c⟩
  | c :: f => by
    obtain ⟨L, hL, hl⟩ := ev_lip M hM f
    obtain ⟨B, hB, hb⟩ := ev_bound K P F h10 M hM f
    refine ⟨K.add (K.mul M L) B, P.nn_add _ _ (P.nn_mul _ _ hM hL) hB, fun x y d hd hx hy hxy => ?_⟩
    apply close_of_sub K P
    have t1 := close_mul K P F h10 hx (close_sub K P (hl x y d hd hx hy hxy))
    have t2 := close_mul K P F h10 (close_sub K P hxy) (hb y hy)
    have t := close_add K P t1 t2
    have e1 : K.add (K.mul x (sub K (ev K f x) (ev K f y))) (K.mul (sub K x y) (ev K f y))
        = sub K (ev K (c :: f) x) (ev K (c :: f) y) := by
      show _ = sub K (K.add c (K.mul x (ev K f x))) (K.add c (K.mul y (ev K f y)))
      unfold sub; lib_ring
    have e2 : K.add (K.mul M (K.mul L d)) (K.mul d B) = K.mul (K.add (K.mul M L) B) d := by lib_ring
    have z : K.add K.zero K.zero = K.zero := by lib_ring
    rw [e1, e2, z] at t
    exact t

include F h10 in
/-- **Polynomials are ε-δ continuous.** -/
theorem ev_ed (f : List R) : CtsED K P (kSp K P) (kSp K P) (ev K f) := fun x e he => by
  obtain ⟨Mx, hMx, hx⟩ := abs_bound K P F x
  let M := K.add Mx K.one
  have hM : P.nn M := P.nn_add _ _ hMx (LibOF.nn_one K P)
  obtain ⟨L, hL, hl⟩ := ev_lip K P F h10 M hM f
  let C := K.add L K.one
  have hC : P.nn C := P.nn_add _ _ hL (LibOF.nn_one K P)
  have hCne : C ≠ K.zero := fun h => h10 (F.antisymm _ (LibOF.nn_one K P) (by
    have q : K.neg K.one = K.add L (K.neg C) := by show _ = K.add L (K.neg (K.add L K.one)); lib_ring
    rw [q, h]
    have q2 : K.add L (K.neg K.zero) = L := by lib_ring
    rw [q2]; exact hL))
  let d0 := K.mul e (F.inv C)
  have e3 : K.mul C d0 = e := by
    show K.mul C (K.mul e (F.inv C)) = e
    have t := F.mul_inv C hCne
    lib_lc K [t] [e]
  have hd0 : PosE K P d0 := ⟨P.nn_mul _ _ he.1 (LibOF.nn_inv K P F _ hC hCne), fun h => he.2 (by
    rw [← e3, h]; lib_ring)⟩
  obtain ⟨d, hd, d1, d2⟩ := min2 K P F hd0 ⟨LibOF.nn_one K P, h10⟩
  refine ⟨d, hd, fun y hy => ?_⟩
  have hyM : Close K P M y K.zero := by
    have t := close_tri K P (close_symm K P hy) hx
    apply close_mono K P _ t
    show P.nn (sub K (K.add Mx K.one) (K.add d Mx))
    have q : sub K (K.add Mx K.one) (K.add d Mx) = sub K K.one d := by unfold sub; lib_ring
    rw [q]; exact d2
  have hxM : Close K P M x K.zero := close_mono K P (le_add_nn K P Mx (LibOF.nn_one K P)) hx
  have c := hl x y d hd.1 hxM hyM hy
  apply close_mono K P _ c
  have m1 : le K P (K.mul L d) (K.mul C d) := by
    show P.nn (sub K (K.mul C d) (K.mul L d))
    have q : sub K (K.mul C d) (K.mul L d) = d := by show sub K (K.mul (K.add L K.one) d) _ = d; unfold sub; lib_ring
    rw [q]; exact hd.1
  have m2 : le K P (K.mul C d) (K.mul C d0) := le_mul_left K P hC d1
  rw [e3] at m2
  exact le_trans K P m1 m2

include F h10 in
/-- **Polynomials are continuous** for the order topology of the field. -/
theorem ev_cont (f : List R) : LibTopo.Cont (mtop K P F h10 (kSp K P)) (mtop K P F h10 (kSp K P)) (ev K f) :=
  cont_of_ed K P F h10 (kSp K P) (kSp K P) (ev K f) (ev_ed K P F h10 f)

end LibPolyCont

#print axioms LibPolyCont.ev_bound
#print axioms LibPolyCont.ev_lip
#print axioms LibPolyCont.ev_ed
#print axioms LibPolyCont.ev_cont
