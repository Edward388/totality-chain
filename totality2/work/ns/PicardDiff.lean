/-
  ns/PicardDiff.lean — T37 goal G795cnB-S6b3 (the difference of two Picard steps): if on the box
      c_k a1_k = a_k + h N(b0)_k,    c_k a2_k = a_k + h N(b1)_k,    b1 = b0 + d  (pointwise),
  then the difference e = a2 - a1 satisfies
      c_k e_k = h (B(d, b1)_k + B(b0, d)_k)          (B = Nonlin2.nonlin2, N(u) = B(u, u)),
  the relation used by ns/PicardContr. From the bilinearity of ns/Nonlin2, ns/Nonlin2S (nonlin2_add1, nonlin2_add2)
  and a componentwise rational identity (no vector ring normalisation).
    sc_diff          the rational identity behind one component
    vec_diff         the vector form
    nonlin2_congr1, nonlin2_congr2   pointwise equal arguments
    nonlin_split     N(b0 + d) = (N(b0) + B(b0, d)) + B(d, b0 + d)
    step_diff        the statement
  Lean 4 core plus ns/Nonlin2S. Proofs by hand.
-/
import ns.Nonlin2S

namespace PicardDiff
open LibRat LibRing GalerkinQ Nonlin2

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **c (p2 - p1) = h (y + x) when c p1 = a + h n0 and c p2 = a + h ((n0 + x) + y).** -/
theorem sc_diff (c h p1 p2 a n0 x y : Q) (x1 : M c p1 = A a (M h n0)) (x2 : M c p2 = A a (M h (A (A n0 x) y))) :
    M c (A p2 (M (N ratR.one) p1)) = M h (A y x) := by
  calc M c (A p2 (M (N ratR.one) p1)) = A (M c p2) (N (M c p1)) := by lib_ring
    _ = A (A a (M h (A (A n0 x) y))) (N (A a (M h n0))) := by rw [x2, x1]
    _ = M h (A y x) := by lib_ring

/-- **The vector form.** -/
theorem vec_diff (c h : Q) (a a1 a2 N0 X Y : V) (h1 : vsc c a1 = vadd a (vsc h N0))
    (h2 : vsc c a2 = vadd a (vsc h (vadd (vadd N0 X) Y))) :
    vsc c (vadd a2 (vneg a1)) = vsc h (vadd Y X) := by
  have xr1 : M c a1.x.re = A a.x.re (M h N0.x.re) := congrArg (fun v : V => v.x.re) h1
  have xi1 : M c a1.x.im = A a.x.im (M h N0.x.im) := congrArg (fun v : V => v.x.im) h1
  have yr1 : M c a1.y.re = A a.y.re (M h N0.y.re) := congrArg (fun v : V => v.y.re) h1
  have yi1 : M c a1.y.im = A a.y.im (M h N0.y.im) := congrArg (fun v : V => v.y.im) h1
  have zr1 : M c a1.z.re = A a.z.re (M h N0.z.re) := congrArg (fun v : V => v.z.re) h1
  have zi1 : M c a1.z.im = A a.z.im (M h N0.z.im) := congrArg (fun v : V => v.z.im) h1
  have xr2 : M c a2.x.re = A a.x.re (M h (A (A N0.x.re X.x.re) Y.x.re)) := congrArg (fun v : V => v.x.re) h2
  have xi2 : M c a2.x.im = A a.x.im (M h (A (A N0.x.im X.x.im) Y.x.im)) := congrArg (fun v : V => v.x.im) h2
  have yr2 : M c a2.y.re = A a.y.re (M h (A (A N0.y.re X.y.re) Y.y.re)) := congrArg (fun v : V => v.y.re) h2
  have yi2 : M c a2.y.im = A a.y.im (M h (A (A N0.y.im X.y.im) Y.y.im)) := congrArg (fun v : V => v.y.im) h2
  have zr2 : M c a2.z.re = A a.z.re (M h (A (A N0.z.re X.z.re) Y.z.re)) := congrArg (fun v : V => v.z.re) h2
  have zi2 : M c a2.z.im = A a.z.im (M h (A (A N0.z.im X.z.im) Y.z.im)) := congrArg (fun v : V => v.z.im) h2
  show (⟨⟨M c (A a2.x.re (M (N ratR.one) a1.x.re)), M c (A a2.x.im (M (N ratR.one) a1.x.im))⟩,
      ⟨M c (A a2.y.re (M (N ratR.one) a1.y.re)), M c (A a2.y.im (M (N ratR.one) a1.y.im))⟩,
      ⟨M c (A a2.z.re (M (N ratR.one) a1.z.re)), M c (A a2.z.im (M (N ratR.one) a1.z.im))⟩⟩ : V)
    = ⟨⟨M h (A Y.x.re X.x.re), M h (A Y.x.im X.x.im)⟩, ⟨M h (A Y.y.re X.y.re), M h (A Y.y.im X.y.im)⟩,
      ⟨M h (A Y.z.re X.z.re), M h (A Y.z.im X.z.im)⟩⟩
  rw [sc_diff c h _ _ _ _ _ _ xr1 xr2, sc_diff c h _ _ _ _ _ _ xi1 xi2, sc_diff c h _ _ _ _ _ _ yr1 yr2,
    sc_diff c h _ _ _ _ _ _ yi1 yi2, sc_diff c h _ _ _ _ _ _ zr1 zr2, sc_diff c h _ _ _ _ _ _ zi1 zi2]

/-- **nonlin2 sees its first argument only through its values.** -/
theorem nonlin2_congr1 (R : Nat) (u u' v : K3 → V) (hu : ∀ q, u q = u' q) (k : K3) :
    nonlin2 R u v k = nonlin2 R u' v k := by
  show vneg (proj k (vsum (box R) (fun p => if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)))
    = vneg (proj k (vsum (box R) (fun p => if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u' p))) (v (ksub k p)) else vz)))
  rw [CNZero.vsum_congr (box R) _ _ (fun p => by rw [hu p])]

/-- **nonlin2 sees its second argument only through its values.** -/
theorem nonlin2_congr2 (R : Nat) (u v v' : K3 → V) (hv : ∀ q, v q = v' q) (k : K3) :
    nonlin2 R u v k = nonlin2 R u v' k := by
  show vneg (proj k (vsum (box R) (fun p => if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)))
    = vneg (proj k (vsum (box R) (fun p => if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v' (ksub k p)) else vz)))
  rw [CNZero.vsum_congr (box R) _ _ (fun p => by rw [hv (ksub k p)])]

/-- **N(b1) = (N(b0) + B(b0, d)) + B(d, b1) when b1 = b0 + d pointwise.** -/
theorem nonlin_split (R : Nat) (b0 d b1 : K3 → V) (hb : ∀ q, b1 q = vadd (b0 q) (d q)) (k : K3) :
    nonlin R b1 k = vadd (vadd (nonlin R b0 k) (nonlin2 R b0 d k)) (nonlin2 R d b1 k) := by
  show nonlin2 R b1 b1 k = _
  rw [nonlin2_congr1 R b1 (fun q => vadd (b0 q) (d q)) b1 hb k, Nonlin2S.nonlin2_add1 R b0 d b1 k,
    nonlin2_congr2 R b0 b1 (fun q => vadd (b0 q) (d q)) hb k, nonlin2_add2 R b0 b0 d k]
  all_goals rfl

/-- **The difference of two Picard steps solves c e = h (B(d, b1) + B(b0, d)).** -/
theorem step_diff (R : Nat) (h : Q) (cK : K3 → Q) (a a1 a2 b0 d b1 : K3 → V)
    (hb : ∀ q, b1 q = vadd (b0 q) (d q))
    (h1 : ∀ k, k ∈ box R → vsc (cK k) (a1 k) = vadd (a k) (vsc h (nonlin R b0 k)))
    (h2 : ∀ k, k ∈ box R → vsc (cK k) (a2 k) = vadd (a k) (vsc h (nonlin R b1 k))) :
    ∀ k, k ∈ box R → vsc (cK k) (vadd (a2 k) (vneg (a1 k))) = vsc h (vadd (nonlin2 R d b1 k) (nonlin2 R b0 d k)) := by
  intro k hk
  have h2' := h2 k hk
  rw [nonlin_split R b0 d b1 hb k] at h2'
  exact vec_diff (cK k) h (a k) (a1 k) (a2 k) (nonlin R b0 k) (nonlin2 R b0 d k) (nonlin2 R d b1 k) (h1 k hk) h2'

end PicardDiff

#print axioms PicardDiff.sc_diff
#print axioms PicardDiff.vec_diff
#print axioms PicardDiff.nonlin2_congr1
#print axioms PicardDiff.nonlin2_congr2
#print axioms PicardDiff.nonlin_split
#print axioms PicardDiff.step_diff
