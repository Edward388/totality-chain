/-
  ns/VsumNeg.lean — T37 goal NS-CN1c-9e4j (3j2, tools) (vector sums over the box): a vector of ns/GalerkinQ is
  determined by its real dot products with the six unit vectors, so identities of vector sums vsum reduce to
  identities of the rational sums lsumK (ns/TriVdot.vsum_dot'):
    eu0 … eu5, dot_e0 … dot_e5   the unit vectors and the coordinates they read
    eq_of_dot                    a . w = b . w for all w gives a = b
    vdot_conj                    conj(a) . w = a . conj(w)
    vsum_neg                     sum over the box of f(-p) = sum over the box of f(p)
    vsum_conj                    conj of a vector sum = vector sum of the conjugates
  These are the reindexing steps of the reality of the nonlinear term (p to -p in the convolution).
  Lean 4 core plus ns/BoxNeg, ns/TriVdot, ns/CNZero. Proofs by hand.
-/
import ns.BoxNeg
import ns.TriVdot
import ns.CNZero

namespace VsumNeg
open LibRat LibRing GalerkinQ FlatV BoxNeg TriVdot

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

def c10 : Cx := ⟨ratR.one, ratR.zero⟩
def c01 : Cx := ⟨ratR.zero, ratR.one⟩
def c00 : Cx := ⟨ratR.zero, ratR.zero⟩

def eu0 : V := ⟨c10, c00, c00⟩
def eu1 : V := ⟨c01, c00, c00⟩
def eu2 : V := ⟨c00, c10, c00⟩
def eu3 : V := ⟨c00, c01, c00⟩
def eu4 : V := ⟨c00, c00, c10⟩
def eu5 : V := ⟨c00, c00, c01⟩

theorem dot_e0 (a : V) : vdot a eu0 = a.x.re := by
  show A (A (A (A (A (M a.x.re ratR.one) (M a.x.im ratR.zero)) (M a.y.re ratR.zero)) (M a.y.im ratR.zero))
    (M a.z.re ratR.zero)) (M a.z.im ratR.zero) = a.x.re
  lib_ring

theorem dot_e1 (a : V) : vdot a eu1 = a.x.im := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.one)) (M a.y.re ratR.zero)) (M a.y.im ratR.zero))
    (M a.z.re ratR.zero)) (M a.z.im ratR.zero) = a.x.im
  lib_ring

theorem dot_e2 (a : V) : vdot a eu2 = a.y.re := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.zero)) (M a.y.re ratR.one)) (M a.y.im ratR.zero))
    (M a.z.re ratR.zero)) (M a.z.im ratR.zero) = a.y.re
  lib_ring

theorem dot_e3 (a : V) : vdot a eu3 = a.y.im := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.zero)) (M a.y.re ratR.zero)) (M a.y.im ratR.one))
    (M a.z.re ratR.zero)) (M a.z.im ratR.zero) = a.y.im
  lib_ring

theorem dot_e4 (a : V) : vdot a eu4 = a.z.re := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.zero)) (M a.y.re ratR.zero)) (M a.y.im ratR.zero))
    (M a.z.re ratR.one)) (M a.z.im ratR.zero) = a.z.re
  lib_ring

theorem dot_e5 (a : V) : vdot a eu5 = a.z.im := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.zero)) (M a.y.re ratR.zero)) (M a.y.im ratR.zero))
    (M a.z.re ratR.zero)) (M a.z.im ratR.one) = a.z.im
  lib_ring

/-- **A vector is determined by its dot products.** -/
theorem eq_of_dot (a b : V) (h : ∀ w, vdot a w = vdot b w) : a = b :=
  CNZero.v_ext a b
    (((dot_e0 a).symm.trans (h eu0)).trans (dot_e0 b))
    (((dot_e1 a).symm.trans (h eu1)).trans (dot_e1 b))
    (((dot_e2 a).symm.trans (h eu2)).trans (dot_e2 b))
    (((dot_e3 a).symm.trans (h eu3)).trans (dot_e3 b))
    (((dot_e4 a).symm.trans (h eu4)).trans (dot_e4 b))
    (((dot_e5 a).symm.trans (h eu5)).trans (dot_e5 b))

theorem vdot_conj (a w : V) : vdot (vconj a) w = vdot a (vconj w) := by
  show A (A (A (A (A (M a.x.re w.x.re) (M (N a.x.im) w.x.im)) (M a.y.re w.y.re)) (M (N a.y.im) w.y.im))
      (M a.z.re w.z.re)) (M (N a.z.im) w.z.im)
    = A (A (A (A (A (M a.x.re w.x.re) (M a.x.im (N w.x.im))) (M a.y.re w.y.re)) (M a.y.im (N w.y.im)))
      (M a.z.re w.z.re)) (M a.z.im (N w.z.im))
  lib_ring

/-- **Reindexing a vector sum over the box by p to -p.** -/
theorem vsum_neg (R : Nat) (f : K3 → V) : vsum (box R) (fun p => f (kneg p)) = vsum (box R) f :=
  eq_of_dot _ _ (fun w => by
    rw [vsum_dot', vsum_dot']
    exact box_neg R (fun p => vdot (f p) w))

/-- **Conjugation commutes with vector sums.** -/
theorem vsum_conj (l : List K3) (f : K3 → V) : vconj (vsum l f) = vsum l (fun p => vconj (f p)) :=
  eq_of_dot _ _ (fun w => by
    rw [vdot_conj, vsum_dot', vsum_dot']
    exact lsum_congr _ _ (fun p => (vdot_conj (f p) w).symm) l)

end VsumNeg

#print axioms VsumNeg.eu0
#print axioms VsumNeg.dot_e0
#print axioms VsumNeg.dot_e1
#print axioms VsumNeg.dot_e2
#print axioms VsumNeg.dot_e3
#print axioms VsumNeg.dot_e4
#print axioms VsumNeg.dot_e5
#print axioms VsumNeg.eq_of_dot
#print axioms VsumNeg.vdot_conj
#print axioms VsumNeg.vsum_neg
#print axioms VsumNeg.vsum_conj
