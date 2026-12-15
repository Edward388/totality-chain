/-
  ns/MfieldDot.lean — T37 goal NS-CN1c-8 (c) (the acute identity for the midpoint field): with
  c = h/2 and the midpoint field m = s - a - c (nonlin R s - nu |k|^2 s) of ns/CNZero, for a real divergence-free
  s the nonlinear part drops out (ns/NonlinOrth) and
    sum over the box of vdot (m k) (s k) = |s|^2 - (a, s) + c nu sum |k|^2 |s_k|^2,
  the identity behind the acute condition of the grid fixed point (ns/GridStepA).
    vdot_sc       vdot (q x) w = q vdot x w
    mfield_dot    one mode
    lsum_sc       sum of q f = q sum f
    mfield_sum    the statement
  Lean 4 core plus ns/NonlinOrth, ns/CNZero. Proofs by hand.
-/
import ns.NonlinOrth
import ns.CNZero

namespace MfieldDot
open LibRat LibRing GalerkinQ GalerkinCN FlatV TriVdot TriZero NonlinOrth CNZero LsumPerm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem vdot_sc (q : Q) (a w : V) : vdot (vsc q a) w = M q (vdot a w) := by
  show A (A (A (A (A (M (M q a.x.re) w.x.re) (M (M q a.x.im) w.x.im)) (M (M q a.y.re) w.y.re))
      (M (M q a.y.im) w.y.im)) (M (M q a.z.re) w.z.re)) (M (M q a.z.im) w.z.im)
    = M q (A (A (A (A (A (M a.x.re w.x.re) (M a.x.im w.x.im)) (M a.y.re w.y.re)) (M a.y.im w.y.im))
      (M a.z.re w.z.re)) (M a.z.im w.z.im))
  lib_ring

/-- One mode of the midpoint field against s. -/
theorem mfield_dot (R : Nat) (ν h : Q) (a s : K3 → V) (k : K3) :
    vdot (mfield R ν h a s k) (s k)
      = A (A (A (vdot (s k) (s k)) (N (vdot (a k) (s k)))) (N (M (mulQ halfQ h) (vdot (nonlin R s k) (s k)))))
        (M (mulQ halfQ h) (M (mulQ ν (k2 k)) (vdot (s k) (s k)))) := by
  have em : mfield R ν h a s k = vadd (vadd (s k) (vneg (a k))) (vneg (vsc (mulQ halfQ h)
      (vadd (nonlin R s k) (vneg (vsc (mulQ ν (k2 k)) (s k)))))) := rfl
  rw [em]
  rw [vdot_add, vdot_add, vdot_neg, vdot_neg, vdot_sc, vdot_add, vdot_neg, vdot_sc]
  generalize vdot (s k) (s k) = S
  generalize vdot (a k) (s k) = P
  generalize vdot (nonlin R s k) (s k) = W
  generalize mulQ halfQ h = c
  generalize mulQ ν (k2 k) = w
  lib_ring

theorem lsum_sc (q : Q) (f : K3 → Q) : ∀ l : List K3, lsumK (fun k => M q (f k)) l = M q (lsumK f l)
  | [] => by
    show ratR.zero = M q ratR.zero
    lib_ring
  | k :: l => by
    show A (M q (f k)) (lsumK (fun k => M q (f k)) l) = M q (A (f k) (lsumK f l))
    rw [lsum_sc q f l]
    lib_ring

/-- **The acute identity for the midpoint field.** -/
theorem mfield_sum (R : Nat) (ν h : Q) (a s : K3 → V) (hR : ∀ k, vconj (s k) = s (kneg k))
    (hdiv : ∀ k, kdot k (s k) = cz) :
    lsumK (fun k => vdot (mfield R ν h a s k) (s k)) (box R)
      = A (A (lsumK (fun k => vdot (s k) (s k)) (box R)) (N (lsumK (fun k => vdot (a k) (s k)) (box R))))
        (M (mulQ halfQ h) (lsumK (fun k => M (mulQ ν (k2 k)) (vdot (s k) (s k))) (box R))) := by
  rw [lsum_congr _ _ (mfield_dot R ν h a s) (box R)]
  rw [← lsum_add', ← lsum_add', ← lsum_add']
  rw [lsum_neg (fun k => vdot (a k) (s k)), lsum_neg (fun k => M (mulQ halfQ h) (vdot (nonlin R s k) (s k))),
    lsum_sc, lsum_sc, nonlin_orth R s hR hdiv]
  generalize lsumK (fun k => vdot (s k) (s k)) (box R) = X
  generalize lsumK (fun k => vdot (a k) (s k)) (box R) = Y
  generalize lsumK (fun k => M (mulQ ν (k2 k)) (vdot (s k) (s k))) (box R) = Z
  generalize mulQ halfQ h = c
  lib_ring

end MfieldDot

#print axioms MfieldDot.vdot_sc
#print axioms MfieldDot.mfield_dot
#print axioms MfieldDot.lsum_sc
#print axioms MfieldDot.mfield_sum
