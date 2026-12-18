/-
  ns/ProjReal.lean — T37 goal NS-CN1c-9e4j (3j2) (reality of the Leray projection): for every mode k and complex
  3-vector w,
      conj (proj k w) = proj (-k) (conj w),
  since |-k|^2 = |k|^2 and (-k) . conj w = -conj (k . w). Componentwise ring identities with the integer signs
  qI(-x) = -qI(x) (ns/Triad.qI_neg) given as hypotheses.
    k2_neg     |-k|^2 = |k|^2
    gre, gim   the ring identities of the real and imaginary parts
    proj_real  the statement
  Lean 4 core plus ns/CNZero, ns/Triad. Proofs by hand.
-/
import ns.CNZero
import ns.Triad

namespace ProjReal
open LibRat LibRing GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem k2_neg (k : K3) : k2 (kneg k) = k2 k := by
  show qI ((-k.1) * (-k.1) + (-k.2.1) * (-k.2.1) + (-k.2.2) * (-k.2.2)) = qI (k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2)
  exact congrArg qI (by lib_int)

theorem gre (a b c a' b' c' d d' u1 u2 u3 ud ι ι' : Q) (ha : a' = N a) (hb : b' = N b) (hc : c' = N c)
    (hd : d' = N d) (hι : ι' = ι) :
    A ud (M (N ratR.one) (M d (M ι (A (A (M a u1) (M b u2)) (M c u3)))))
      = A ud (M (N ratR.one) (M d' (M ι' (A (A (M a' u1) (M b' u2)) (M c' u3))))) := by
  rw [ha, hb, hc, hd, hι]
  lib_ring

theorem gim (a b c a' b' c' d d' v1 v2 v3 vd ι ι' : Q) (ha : a' = N a) (hb : b' = N b) (hc : c' = N c)
    (hd : d' = N d) (hι : ι' = ι) :
    N (A vd (M (N ratR.one) (M d (M ι (A (A (M a v1) (M b v2)) (M c v3))))))
      = A (N vd) (M (N ratR.one) (M d' (M ι' (A (A (M a' (N v1)) (M b' (N v2))) (M c' (N v3)))))) := by
  rw [ha, hb, hc, hd, hι]
  lib_ring

/-- **The projection commutes with conjugation (with k to -k).** -/
theorem proj_real (k : K3) (w : V) : vconj (proj k w) = proj (kneg k) (vconj w) := by
  have hι : invQ (k2 (kneg k)) = invQ (k2 k) := congrArg invQ (k2_neg k)
  have n1 : qI (-k.1) = N (qI k.1) := Triad.qI_neg k.1
  have n2 : qI (-k.2.1) = N (qI k.2.1) := Triad.qI_neg k.2.1
  have n3 : qI (-k.2.2) = N (qI k.2.2) := Triad.qI_neg k.2.2
  exact CNZero.v_ext _ _
    (gre _ _ _ _ _ _ _ _ w.x.re w.y.re w.z.re w.x.re _ _ n1 n2 n3 n1 hι)
    (gim _ _ _ _ _ _ _ _ w.x.im w.y.im w.z.im w.x.im _ _ n1 n2 n3 n1 hι)
    (gre _ _ _ _ _ _ _ _ w.x.re w.y.re w.z.re w.y.re _ _ n1 n2 n3 n2 hι)
    (gim _ _ _ _ _ _ _ _ w.x.im w.y.im w.z.im w.y.im _ _ n1 n2 n3 n2 hι)
    (gre _ _ _ _ _ _ _ _ w.x.re w.y.re w.z.re w.z.re _ _ n1 n2 n3 n3 hι)
    (gim _ _ _ _ _ _ _ _ w.x.im w.y.im w.z.im w.z.im _ _ n1 n2 n3 n3 hι)

end ProjReal

#print axioms ProjReal.k2_neg
#print axioms ProjReal.gre
#print axioms ProjReal.gim
#print axioms ProjReal.proj_real
