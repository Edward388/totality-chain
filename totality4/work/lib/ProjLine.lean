/-
  lib/ProjLine.lean — T46 shared library: 2×2 matrices acting on the projective line, in homogeneous coordinates
  (any commutative ring; M2, mmul, det2 of lib/HamSplit):
    br v w        the bracket [v w] = v₁ w₂ − v₂ w₁
    app M v       M v
    br_app        [M v, M w] = det M · [v w]
    cr_inv        cross-ratio invariance in product form:
                  [M v1, M v3][M v2, M v4] · [v2 v3][v1 v4] = [v1 v3][v2 v4] · [M v2, M v3][M v1, M v4]
    plucker       [12][34] − [13][24] + [14][23] = 0
    app_mul       (P Q) v = P (Q v)
    fixed_form    [v, M v] = c x² + (d − a) x y − b y²       (v = (x, y), M = [[a, b], [c, d]])
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2Elem

namespace LibProjLine
open DetChain LibRing LibHamSplit

variable {R : Type} (K : CRing R)

def br (v w : R × R) : R := K.add (K.mul v.1 w.2) (K.neg (K.mul v.2 w.1))

def app (M : M2 R) (v : R × R) : R × R := (K.add (K.mul M.m00 v.1) (K.mul M.m01 v.2), K.add (K.mul M.m10 v.1) (K.mul M.m11 v.2))

theorem br_app : ∀ (M : M2 R) (v w : R × R), br K (app K M v) (app K M w) = K.mul (LibHamSplit.det2 K M) (br K v w)
  | ⟨a, b, c, d⟩, (x1, y1), (x2, y2) => by simp only [br, app, LibHamSplit.det2]; lib_ring

theorem cr_inv (M : M2 R) (v1 v2 v3 v4 : R × R) :
    K.mul (K.mul (br K (app K M v1) (app K M v3)) (br K (app K M v2) (app K M v4))) (K.mul (br K v2 v3) (br K v1 v4)) =
    K.mul (K.mul (br K v1 v3) (br K v2 v4)) (K.mul (br K (app K M v2) (app K M v3)) (br K (app K M v1) (app K M v4))) := by
  rw [br_app, br_app, br_app, br_app]
  generalize LibHamSplit.det2 K M = D
  generalize br K v1 v3 = p; generalize br K v2 v4 = q; generalize br K v2 v3 = r; generalize br K v1 v4 = s
  lib_ring

theorem plucker : ∀ v1 v2 v3 v4 : R × R,
    K.add (K.add (K.mul (br K v1 v2) (br K v3 v4)) (K.neg (K.mul (br K v1 v3) (br K v2 v4)))) (K.mul (br K v1 v4) (br K v2 v3)) = K.zero
  | (x1, y1), (x2, y2), (x3, y3), (x4, y4) => by simp only [br]; lib_ring

theorem app_mul : ∀ (P Q : M2 R) (v : R × R), app K (mmul K P Q) v = app K P (app K Q v)
  | ⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩, (x, y) => by
    apply Prod.ext
    · simp only [app, mmul]; lib_ring
    · simp only [app, mmul]; lib_ring

theorem fixed_form : ∀ (M : M2 R) (x y : R),
    br K (x, y) (app K M (x, y)) = K.add (K.add (K.mul M.m10 (K.mul x x)) (K.mul (K.add M.m11 (K.neg M.m00)) (K.mul x y)))
      (K.neg (K.mul M.m01 (K.mul y y)))
  | ⟨a, b, c, d⟩, x, y => by simp only [br, app]; lib_ring

end LibProjLine

#print axioms LibProjLine.br_app
#print axioms LibProjLine.cr_inv
#print axioms LibProjLine.plucker
#print axioms LibProjLine.app_mul
#print axioms LibProjLine.fixed_form
