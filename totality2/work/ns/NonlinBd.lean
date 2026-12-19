/-
  ns/NonlinBd.lean — T37 goal G795cnB-S2c (one mode of the Galerkin nonlinearity, componentwise): if every u p is
  bounded componentwise by L p >= 0 and |k|^2 /= 0, then
      |N(u)_k| <= 4 sum_{p in box} 2 |k - p|_1 L_p L_{k-p}     (componentwise, |q|_1 = |q1| + |q2| + |q3|),
  from the triad bound (ns/VsumBd.vbd_tri), the list sum (vbd_vsum) and the Leray projection (ns/ProjBd.vbd_proj).
  The convolution form of the l^1 estimate of the small-data route G795cnB-S.
    triB        the bound of one triad term
    vbd_nonlin  the statement
  Lean 4 core plus ns/ProjBd. Proofs by hand.
-/
import ns.ProjBd

namespace NonlinBd
open LibRat LibRing GalerkinQ BdLip CxBd VsumBd ProjBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The bound of the triad term at p: 2 |q|_1 L_p L_q, q = k - p. -/
def triB (L : K3 → Q) (k p : K3) : Q :=
  A (M (A (A (M (qAbs (ksub k p).1) (L p)) (M (qAbs (ksub k p).2.1) (L p))) (M (qAbs (ksub k p).2.2) (L p))) (L (ksub k p)))
    (M (A (A (M (qAbs (ksub k p).1) (L p)) (M (qAbs (ksub k p).2.1) (L p))) (M (qAbs (ksub k p).2.2) (L p))) (L (ksub k p)))

/-- **One mode of the nonlinearity is bounded by 4 times the sum of the triad bounds.** -/
theorem vbd_nonlin (R : Nat) (u : K3 → V) (L : K3 → Q) (hu : ∀ p, VBd (u p) (L p)) (hL : ∀ p, ratPos.nn (L p))
    (k : K3) (hk : k2 k ≠ zeroQ) :
    VBd (nonlin R u k)
      (M ratR.one (A (qsum (box R) (triB L k)) (A (A (qsum (box R) (triB L k)) (qsum (box R) (triB L k)))
        (qsum (box R) (triB L k))))) := by
  have hs := vbd_vsum (box R) (fun p =>
      if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (u (ksub k p)) else vz) (triB L k)
    (fun p _ => vbd_tri R u k p (L p) (L (ksub k p)) (hu p) (hu (ksub k p)) (hL (ksub k p)))
  have hp := vbd_proj k hk _ _ hs
  have hn' : Bd (N ratR.one) ratR.one :=
    ⟨nn_eq (A ratR.one (N (N ratR.one))) (A ratR.one ratR.one) (by lib_ring) (ratPos.nn_add _ _ ex_one_nn ex_one_nn),
     nn_eq (A ratR.one (N ratR.one)) ratR.zero (by lib_ring) ratPos.nn_zero⟩
  have hn : Bd (negQ oneQ) ratR.one := hn'
  exact vbd_sc _ _ _ _ hn hp

end NonlinBd

#print axioms NonlinBd.triB
#print axioms NonlinBd.vbd_nonlin
