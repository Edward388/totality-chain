/-
  ns/TriStep.lean — T37 (goal G859c2-s3k, piece a): the enstrophy step of the implicit-viscosity Galerkin scheme
  (1 + hνw) a' = a + hN with the trilinear term kept (no Young on a'·N), over any commutative ring with a cone:
    mode_tri   ν w|a'|² + 2h ν² w²|a'|² ≤ ν w|a|² + 2h ν w (a'·N)     (slack ν w|a' − a|², an identity)
    tri_step   ν Z' + 2h ν² A' ≤ ν Z + 2h ν Σ_r w_r (a'_r·N_r),
  the step form of ns/YoungCubic (Q_{t+1} ≤ ν Z_t + h T_t with T_t = 2ν Σ w a'·N, after dropping h ν² A' ≥ 0), whose
  nonlinear term is the trilinear form ⟨N, Δa'⟩ — the term that the 3D interpolation bound T ≲ Z^{3/4}A^{3/4} controls.

  Lean 4 core plus ns/EnstStep.
-/
import ns.EnstStep

namespace TriStep
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstStep

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem mode_tri (h ν w : R) (hν : P.nn ν) (hw : P.nn w) (a' a N : V3 R) (hs : Step K h ν w a' a N) :
    Le K P (K.add (K.mul (K.mul ν w) (dot3 K a' a'))
        (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul w w)) (dot3 K a' a'))))
      (K.add (K.mul (K.mul ν w) (dot3 K a a)) (K.mul (K.add h h) (K.mul (K.mul ν w) (dot3 K a' N)))) := by
  have hνw : P.nn (K.mul ν w) := P.nn_mul _ _ hν hw
  let dv : V3 R := ⟨K.add a'.x (K.neg a.x), K.add a'.y (K.neg a.y), K.add a'.z (K.neg a.z)⟩
  refine ⟨K.mul (K.mul ν w) (dot3 K dv dv), P.nn_mul _ _ hνw (dot3_nn K P dv), ?_⟩
  have ex := comp_eq K h ν w a'.x a.x N.x hs.1
  have ey := comp_eq K h ν w a'.y a.y N.y hs.2.1
  have ez := comp_eq K h ν w a'.z a.z N.z hs.2.2
  show K.add (K.add (K.mul (K.mul ν w) (dot3 K a' a'))
        (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul w w)) (dot3 K a' a'))))
      (K.mul (K.mul ν w) (dot3 K dv dv))
    = K.add (K.mul (K.mul ν w) (dot3 K a a)) (K.mul (K.add h h) (K.mul (K.mul ν w) (dot3 K a' N)))
  unfold dot3
  show K.add (K.add (K.mul (K.mul ν w) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))
        (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul w w))
          (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))))
      (K.mul (K.mul ν w) (K.add (K.add (K.mul (K.add a'.x (K.neg a.x)) (K.add a'.x (K.neg a.x)))
          (K.mul (K.add a'.y (K.neg a.y)) (K.add a'.y (K.neg a.y)))) (K.mul (K.add a'.z (K.neg a.z)) (K.add a'.z (K.neg a.z)))))
    = K.add (K.mul (K.mul ν w) (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z)))
      (K.mul (K.add h h) (K.mul (K.mul ν w) (K.add (K.add (K.mul a'.x N.x) (K.mul a'.y N.y)) (K.mul a'.z N.z))))
  rw [ex, ey, ez]
  lib_ring

theorem tri_step (l : List I) (h ν : R) (hν : P.nn ν) (w : I → R) (hw : ∀ r, P.nn (w r))
    (a' a N : I → V3 R) (hs : ∀ r, Step K h ν (w r) (a' r) (a r) (N r)) :
    Le K P (K.add (K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul (K.add h h) (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l)))
      (K.add (K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul (K.mul (K.add h h) ν) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (N r))) l))) := by
  have t := lsum_le K P _ _ (fun r => mode_tri K P h ν (w r) hν (hw r) (a' r) (a r) (N r) (hs r)) l
  rw [lsum_add, lsum_add] at t
  have e1 : lsum K (fun r => K.mul (K.mul ν (w r)) (dot3 K (a' r) (a' r))) l
      = K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e2 : lsum K (fun r => K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul (w r) (w r))) (dot3 K (a' r) (a' r)))) l
      = K.mul (K.mul (K.add h h) (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e3 : lsum K (fun r => K.mul (K.mul ν (w r)) (dot3 K (a r) (a r))) l
      = K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e4 : lsum K (fun r => K.mul (K.add h h) (K.mul (K.mul ν (w r)) (dot3 K (a' r) (N r)))) l
      = K.mul (K.mul (K.add h h) ν) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (N r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [e1, e2, e3, e4] at t
  exact t

end Gen

end TriStep

#print axioms TriStep.mode_tri
#print axioms TriStep.tri_step
