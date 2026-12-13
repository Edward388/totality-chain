/-
  ns/TriVdot.lean — T37 goal NS-CN1c-8c1 (iv-a) (energy orthogonality, one mode): the real dot product of the
  Galerkin nonlinearity of ns/GalerkinQ with a divergence-free mode is minus a sum of triad terms of ns/Triad:
    vdot (nonlin R u k) (u k) = - sum over p in the box of [k - p in the box] tri (k - p) (u p) (u (k - p)) (conj (u k)).
    vdot_tri    vdot (vcm (cI Z) b) w = Re[i Z (b . conj w)]
    vdot_neg, vdot_add, vdot_vz    linearity of vdot in the first argument
    vsum_dot    vdot of a vsum is the lsumK of the vdots
    nonlin_dot  the statement
  Lean 4 core plus ns/ProjDot, ns/Triad. Proofs by hand.
-/
import ns.ProjDot
import ns.Triad

namespace TriVdot
open LibRat LibRing GalerkinQ FlatV Triad

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Re[i Z (b . conj w)]. -/
def tri' (Z : Cx) (b w : V) : Q := (cmul (cI Z) (bil b (vconj w))).re

theorem vdot_tri (Z : Cx) (b w : V) : vdot (vcm (cI Z) b) w = tri' Z b w := by
  show (A (A (A (A (A (M (A (M (N Z.im) b.x.re) (N (M Z.re b.x.im))) w.x.re) (M (A (M (N Z.im) b.x.im) (M Z.re b.x.re)) w.x.im)) (M (A (M (N Z.im) b.y.re) (N (M Z.re b.y.im))) w.y.re)) (M (A (M (N Z.im) b.y.im) (M Z.re b.y.re)) w.y.im)) (M (A (M (N Z.im) b.z.re) (N (M Z.re b.z.im))) w.z.re)) (M (A (M (N Z.im) b.z.im) (M Z.re b.z.re)) w.z.im))
    = (A (M (N Z.im) (A (A (A (M b.x.re w.x.re) (N (M b.x.im (N w.x.im)))) (A (M b.y.re w.y.re) (N (M b.y.im (N w.y.im))))) (A (M b.z.re w.z.re) (N (M b.z.im (N w.z.im)))))) (N (M Z.re (A (A (A (M b.x.re (N w.x.im)) (M b.x.im w.x.re)) (A (M b.y.re (N w.y.im)) (M b.y.im w.y.re))) (A (M b.z.re (N w.z.im)) (M b.z.im w.z.re))))))
  lib_ring

theorem vdot_neg (a w : V) : vdot (vneg a) w = N (vdot a w) := by
  show A (A (A (A (A (M (M (N ratR.one) a.x.re) w.x.re) (M (M (N ratR.one) a.x.im) w.x.im))
      (M (M (N ratR.one) a.y.re) w.y.re)) (M (M (N ratR.one) a.y.im) w.y.im))
      (M (M (N ratR.one) a.z.re) w.z.re)) (M (M (N ratR.one) a.z.im) w.z.im)
    = N (A (A (A (A (A (M a.x.re w.x.re) (M a.x.im w.x.im)) (M a.y.re w.y.re)) (M a.y.im w.y.im))
      (M a.z.re w.z.re)) (M a.z.im w.z.im))
  lib_ring

theorem vdot_add (a b w : V) : vdot (vadd a b) w = A (vdot a w) (vdot b w) := by
  show A (A (A (A (A (M (A a.x.re b.x.re) w.x.re) (M (A a.x.im b.x.im) w.x.im))
      (M (A a.y.re b.y.re) w.y.re)) (M (A a.y.im b.y.im) w.y.im))
      (M (A a.z.re b.z.re) w.z.re)) (M (A a.z.im b.z.im) w.z.im)
    = A (A (A (A (A (A (M a.x.re w.x.re) (M a.x.im w.x.im)) (M a.y.re w.y.re)) (M a.y.im w.y.im))
      (M a.z.re w.z.re)) (M a.z.im w.z.im))
      (A (A (A (A (A (M b.x.re w.x.re) (M b.x.im w.x.im)) (M b.y.re w.y.re)) (M b.y.im w.y.im))
      (M b.z.re w.z.re)) (M b.z.im w.z.im))
  lib_ring

theorem vdot_vz (w : V) : vdot vz w = ratR.zero := by
  show A (A (A (A (A (M ratR.zero w.x.re) (M ratR.zero w.x.im)) (M ratR.zero w.y.re)) (M ratR.zero w.y.im))
      (M ratR.zero w.z.re)) (M ratR.zero w.z.im) = ratR.zero
  lib_ring

theorem vsum_dot (f : K3 → V) (w : V) : ∀ (l : List K3) (acc : V),
    vdot (l.foldl (fun s p => vadd s (f p)) acc) w = A (vdot acc w) (lsumK (fun p => vdot (f p) w) l)
  | [], acc => by
    show vdot acc w = A (vdot acc w) ratR.zero
    lib_ring
  | p :: l, acc => by
    show vdot (l.foldl (fun s p => vadd s (f p)) (vadd acc (f p))) w
      = A (vdot acc w) (A (vdot (f p) w) (lsumK (fun p => vdot (f p) w) l))
    rw [vsum_dot f w l (vadd acc (f p)), vdot_add]
    lib_ring

theorem vsum_dot' (f : K3 → V) (w : V) (l : List K3) :
    vdot (vsum l f) w = lsumK (fun p => vdot (f p) w) l := by
  unfold vsum
  rw [vsum_dot f w l vz, vdot_vz]
  lib_ring

/-- The triad summand of one mode. -/
def term (R : Nat) (u : K3 → V) (k p : K3) : Q :=
  match inBox R (ksub k p) with
  | true => tri (ksub k p) (u p) (u (ksub k p)) (vconj (u k))
  | false => ratR.zero

theorem term_eq (R : Nat) (u : K3 → V) (k p : K3) :
    vdot (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz) (u k)
      = term R u k p := by
  unfold term
  cases inBox R (ksub k p) with
  | true =>
    show vdot (vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p))) (u k) = tri (ksub k p) (u p) (u (ksub k p)) (vconj (u k))
    exact vdot_tri _ _ _
  | false => exact vdot_vz _

/-- **One mode of the energy sum.** -/
theorem nonlin_dot (R : Nat) (u : K3 → V) (k : K3) (hk : kdot k (u k) = cz) :
    vdot (nonlin R u k) (u k) = N (lsumK (term R u k) (box R)) := by
  unfold nonlin
  rw [vdot_neg, ProjDot.proj_dot k _ (u k) hk, vsum_dot', lsum_congr _ _ (term_eq R u k)]

end TriVdot

#print axioms TriVdot.tri'
#print axioms TriVdot.vdot_tri
#print axioms TriVdot.vdot_neg
#print axioms TriVdot.vdot_add
#print axioms TriVdot.vdot_vz
#print axioms TriVdot.vsum_dot
#print axioms TriVdot.vsum_dot'
#print axioms TriVdot.term
#print axioms TriVdot.term_eq
#print axioms TriVdot.nonlin_dot
