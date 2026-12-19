/-
  ns/VsumBd.lean — T37 goal G795cnB-S2a (bounds for the convolution sum of the Galerkin nonlinearity): a list sum
  vsum l f of vectors bounded by b p is bounded by the sum of the b p (left folds), multiplication by i keeps
  componentwise bounds, and the triad term i (k-p . u_p) u_{k-p} (or zero off the box) is bounded by
  2 (|q1| + |q2| + |q3|) L_p L_q, q = k - p. Componentwise bounds as in ns/CxBd.
    bd_nn, vbd_zero, vbd_mono  bounds are nonnegative, the zero vector, enlarging the bound
    vbd_fold, vbd_vsum         list sums
    cbd_cI                     multiplication by i
    vbd_tri                    the triad term
  Lean 4 core plus ns/CxBd. Proofs by hand.
-/
import ns.CxBd

namespace VsumBd
open LibRat LibRing GalerkinQ BdLip CxBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem bd_zero' (L : Q) (hL : ratPos.nn L) : Bd ratR.zero L :=
  ⟨nn_eq _ L (by lib_ring) hL, nn_eq _ L (by lib_ring) hL⟩

/-- **A bound is nonnegative.** -/
theorem bd_nn (x L : Q) (h : Bd x L) : ratPos.nn L := by
  have e := half_two L
  have f : M (A ratR.one ratR.one) L = A (A L (N x)) (A L x) := by lib_ring
  rw [f] at e
  rw [← e]
  exact ratPos.nn_mul _ _ half_nn (ratPos.nn_add _ _ h.1 h.2)

theorem vbd_zero (L : Q) (hL : ratPos.nn L) : VBd vz L :=
  ⟨⟨bd_zero' L hL, bd_zero' L hL⟩, ⟨bd_zero' L hL, bd_zero' L hL⟩, ⟨bd_zero' L hL, bd_zero' L hL⟩⟩

theorem vbd_mono (v : V) (L K : Q) (h : VBd v L) (hK : ratPos.nn (A K (N L))) : VBd v K :=
  ⟨cbd_mono _ _ _ h.1 hK, cbd_mono _ _ _ h.2.1 hK, cbd_mono _ _ _ h.2.2 hK⟩

/-- **A left fold of bounded vectors is bounded by the left fold of the bounds.** -/
theorem vbd_fold (f : K3 → V) (b : K3 → Q) : ∀ (l : List K3) (s : V) (Ls : Q), VBd s Ls →
    (∀ p, p ∈ l → VBd (f p) (b p)) →
    VBd (l.foldl (fun s p => vadd s (f p)) s) (l.foldl (fun s p => addQ s (b p)) Ls)
  | [], _, _, hs, _ => hs
  | p :: l, s, Ls, hs, h =>
    vbd_fold f b l (vadd s (f p)) (addQ Ls (b p)) (vbd_add _ _ _ _ hs (h p (List.Mem.head _)))
      (fun q hq => h q (List.Mem.tail _ hq))

/-- **vsum l f is bounded by qsum l b.** -/
theorem vbd_vsum (l : List K3) (f : K3 → V) (b : K3 → Q) (h : ∀ p, p ∈ l → VBd (f p) (b p)) :
    VBd (vsum l f) (qsum l b) :=
  vbd_fold f b l vz zeroQ (vbd_zero ratR.zero ratPos.nn_zero) h

/-- **Multiplication by i keeps componentwise bounds.** -/
theorem cbd_cI (c : Cx) (L : Q) (h : CBd c L) : CBd (cI c) L :=
  ⟨bd_neg _ _ h.2, h.1⟩

/-- **The triad term is bounded by 2 (|q1| + |q2| + |q3|) L_p L_q.** -/
theorem vbd_tri (R : Nat) (u : K3 → V) (k p : K3) (Lp Lq : Q) (hp : VBd (u p) Lp) (hq : VBd (u (ksub k p)) Lq)
    (hLq : ratPos.nn Lq) :
    VBd (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz)
      (A (M (A (A (M (qAbs (ksub k p).1) Lp) (M (qAbs (ksub k p).2.1) Lp)) (M (qAbs (ksub k p).2.2) Lp)) Lq)
        (M (A (A (M (qAbs (ksub k p).1) Lp) (M (qAbs (ksub k p).2.1) Lp)) (M (qAbs (ksub k p).2.2) Lp)) Lq)) := by
  have hv := vbd_cm _ _ _ _ (cbd_cI _ _ (cbd_kdot (ksub k p) (u p) Lp hp)) hq
  cases inBox R (ksub k p) with
  | true => exact hv
  | false =>
    have hK := bd_nn _ _ (cbd_kdot (ksub k p) (u p) Lp hp).1
    exact vbd_zero _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hK hLq) (ratPos.nn_mul _ _ hK hLq))

end VsumBd

#print axioms VsumBd.bd_zero'
#print axioms VsumBd.bd_nn
#print axioms VsumBd.vbd_zero
#print axioms VsumBd.vbd_mono
#print axioms VsumBd.vbd_fold
#print axioms VsumBd.vbd_vsum
#print axioms VsumBd.cbd_cI
#print axioms VsumBd.vbd_tri
