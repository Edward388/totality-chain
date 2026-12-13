/-
  ns/ProjDot.lean — T37 goal NS-CN1c-8c1 (i) (energy orthogonality, the projection): the Leray projection of
  ns/GalerkinQ is symmetric against divergence-free vectors for the real dot product of ns/FlatV:
  if k·s = 0 then vdot (proj k w) s = vdot w s (proj k w = w − k (k·w)/|k|², and vdot (k c) s = Re(c · conj(k·s))).
    dot_id      the identity on coordinates: vdot (proj k w) s = vdot w s − (c_re (k·s)_re + c_im (k·s)_im)
    proj_dot    the statement
  Lean 4 core plus ns/FlatV. Proofs by hand.
-/
import ns.FlatV

namespace ProjDot
open LibRat LibRing GalerkinQ FlatV

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem dot_id (w1 w2 w3 w4 w5 w6 s1 s2 s3 s4 s5 s6 k1 k2 k3 cr ci : Q) :
    (A (A (A (A (A (M (A w1 (M (N ratR.one) (M k1 cr))) s1) (M (A w2 (M (N ratR.one) (M k1 ci))) s2)) (M (A w3 (M (N ratR.one) (M k2 cr))) s3)) (M (A w4 (M (N ratR.one) (M k2 ci))) s4)) (M (A w5 (M (N ratR.one) (M k3 cr))) s5)) (M (A w6 (M (N ratR.one) (M k3 ci))) s6))
      = (A (A (A (A (A (A (M w1 s1) (M w2 s2)) (M w3 s3)) (M w4 s4)) (M w5 s5)) (M w6 s6)) (N (A (M cr (A (A (M k1 s1) (M k2 s3)) (M k3 s5))) (M ci (A (A (M k1 s2) (M k2 s4)) (M k3 s6)))))) := by
  lib_ring

/-- **Re⟨proj k w, s⟩ = Re⟨w, s⟩ for k · s = 0.** -/
theorem proj_dot (k : K3) (w s : V) (hs : kdot k s = cz) : vdot (proj k w) s = vdot w s := by
  have hre : (A (A (M (qI k.1) s.x.re) (M (qI k.2.1) s.y.re)) (M (qI k.2.2) s.z.re)) = ratR.zero := congrArg Cx.re hs
  have him : (A (A (M (qI k.1) s.x.im) (M (qI k.2.1) s.y.im)) (M (qI k.2.2) s.z.im)) = ratR.zero := congrArg Cx.im hs
  show (A (A (A (A (A (M (A w.x.re (M (N ratR.one) (M (qI k.1) (csc (invQ (k2 k)) (kdot k w)).re))) s.x.re) (M (A w.x.im (M (N ratR.one) (M (qI k.1) (csc (invQ (k2 k)) (kdot k w)).im))) s.x.im)) (M (A w.y.re (M (N ratR.one) (M (qI k.2.1) (csc (invQ (k2 k)) (kdot k w)).re))) s.y.re)) (M (A w.y.im (M (N ratR.one) (M (qI k.2.1) (csc (invQ (k2 k)) (kdot k w)).im))) s.y.im)) (M (A w.z.re (M (N ratR.one) (M (qI k.2.2) (csc (invQ (k2 k)) (kdot k w)).re))) s.z.re)) (M (A w.z.im (M (N ratR.one) (M (qI k.2.2) (csc (invQ (k2 k)) (kdot k w)).im))) s.z.im))
    = (A (A (A (A (A (M w.x.re s.x.re) (M w.x.im s.x.im)) (M w.y.re s.y.re)) (M w.y.im s.y.im)) (M w.z.re s.z.re)) (M w.z.im s.z.im))
  rw [dot_id, hre, him]
  lib_ring

end ProjDot

#print axioms ProjDot.dot_id
#print axioms ProjDot.proj_dot
