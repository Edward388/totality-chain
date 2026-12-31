/-
  ns/SW1.lean — T37 goal G795cnR3-S3d-1 (the integer weight of the Y chain): s(k) = |k1| + |k2| + |k3| (rational, the
  l1 norm of k). It is subadditive, s(k) <= s(p) + s(k - p), and comparable to |k|^2: |k|^2 <= s(k)^2 <= 3 |k|^2.
  With it the Wiener norm Y = sum s(k) |u_k| bounds the enstrophy, sum |k|^2 |u_k|^2 <= Y^2, and the nonlinear term
  keeps a one-derivative weight, which the |k|^2-weighted chain (ns/MidRunW) cannot give.
    sw, sw_mk       the weight
    sw_nn           s(k) >= 0
    sw_tri          s(k) <= s(p) + s(k - p)
    sw_sq_ge        |k|^2 <= s(k)^2
    sw_sq_le        s(k)^2 <= 3 |k|^2
  Lean 4 core plus ns/WConv, ns/VAbs. Proofs by hand.
-/
import ns.WConv
import ns.VAbs
import hodge.PpLip

namespace SW1
open LibRat LibRing GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The l1 weight s(k) = |k1| + |k2| + |k3|. -/
def sw (k : K3) : Q := A (A (Open.RQ.absQ (qI k.1)) (Open.RQ.absQ (qI k.2.1))) (Open.RQ.absQ (qI k.2.2))

theorem sw_nn (k : K3) : ratPos.nn (sw k) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (QAbs.abs_nn _) (QAbs.abs_nn _)) (QAbs.abs_nn _)

theorem abs_split (x y : Q) : ratPos.nn (A (A (Open.RQ.absQ y) (Open.RQ.absQ (A x (N y)))) (N (Open.RQ.absQ x))) := by
  have e : x = A y (A x (N y)) := by lib_ring
  have t := VAbs.abs_tri y (A x (N y))
  rw [← e] at t
  exact t

/-- **s(k) <= s(p) + s(k - p).** -/
theorem sw_tri (k p : K3) : ratPos.nn (A (A (sw p) (sw (ksub k p))) (N (sw k))) := by
  have e1 : sw (ksub k p) = A (A (Open.RQ.absQ (qI (k.1 - p.1))) (Open.RQ.absQ (qI (k.2.1 - p.2.1)))) (Open.RQ.absQ (qI (k.2.2 - p.2.2))) := rfl
  rw [e1, WConv.qI_sub, WConv.qI_sub, WConv.qI_sub]
  have t1 := abs_split (qI k.1) (qI p.1)
  have t2 := abs_split (qI k.2.1) (qI p.2.1)
  have t3 := abs_split (qI k.2.2) (qI p.2.2)
  show ratPos.nn (A (A (A (A (Open.RQ.absQ (qI p.1)) (Open.RQ.absQ (qI p.2.1))) (Open.RQ.absQ (qI p.2.2)))
    (A (A (Open.RQ.absQ (A (qI k.1) (N (qI p.1)))) (Open.RQ.absQ (A (qI k.2.1) (N (qI p.2.1))))) (Open.RQ.absQ (A (qI k.2.2) (N (qI p.2.2))))))
    (N (A (A (Open.RQ.absQ (qI k.1)) (Open.RQ.absQ (qI k.2.1))) (Open.RQ.absQ (qI k.2.2)))))
  generalize Open.RQ.absQ (qI p.1) = a1 at t1 ⊢
  generalize Open.RQ.absQ (qI p.2.1) = a2 at t2 ⊢
  generalize Open.RQ.absQ (qI p.2.2) = a3 at t3 ⊢
  generalize Open.RQ.absQ (A (qI k.1) (N (qI p.1))) = b1 at t1 ⊢
  generalize Open.RQ.absQ (A (qI k.2.1) (N (qI p.2.1))) = b2 at t2 ⊢
  generalize Open.RQ.absQ (A (qI k.2.2) (N (qI p.2.2))) = b3 at t3 ⊢
  generalize Open.RQ.absQ (qI k.1) = c1 at t1 ⊢
  generalize Open.RQ.absQ (qI k.2.1) = c2 at t2 ⊢
  generalize Open.RQ.absQ (qI k.2.2) = c3 at t3 ⊢
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 t2) t3)

theorem sq_abs (x : Q) : M (Open.RQ.absQ x) (Open.RQ.absQ x) = M x x := QAbs.abs_sq x

/-- **|k|^2 <= s(k)^2.** -/
theorem sw_sq_ge (k : K3) : ratPos.nn (A (M (sw k) (sw k)) (N (k2 k))) := by
  have e2 : k2 k = k2 (k.1, k.2.1, k.2.2) := rfl
  rw [e2, WConv.k2_mk]
  show ratPos.nn (A (M (A (A (Open.RQ.absQ (qI k.1)) (Open.RQ.absQ (qI k.2.1))) (Open.RQ.absQ (qI k.2.2)))
      (A (A (Open.RQ.absQ (qI k.1)) (Open.RQ.absQ (qI k.2.1))) (Open.RQ.absQ (qI k.2.2))))
    (N (A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M (qI k.2.2) (qI k.2.2)))))
  rw [← sq_abs (qI k.1), ← sq_abs (qI k.2.1), ← sq_abs (qI k.2.2)]
  have n1 := QAbs.abs_nn (qI k.1)
  have n2 := QAbs.abs_nn (qI k.2.1)
  have n3 := QAbs.abs_nn (qI k.2.2)
  generalize Open.RQ.absQ (qI k.1) = a at n1 ⊢
  generalize Open.RQ.absQ (qI k.2.1) = b at n2 ⊢
  generalize Open.RQ.absQ (qI k.2.2) = c at n3 ⊢
  have t : ratPos.nn (A (A (M a b) (M a c)) (M b c)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ n1 n2) (ratPos.nn_mul _ _ n1 n3)) (ratPos.nn_mul _ _ n2 n3)
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ t t)

/-- **s(k)^2 <= 3 |k|^2.** -/
theorem sw_sq_le (k : K3) : ratPos.nn (A (A (A (k2 k) (k2 k)) (k2 k)) (N (M (sw k) (sw k)))) := by
  have e2 : k2 k = k2 (k.1, k.2.1, k.2.2) := rfl
  rw [e2, WConv.k2_mk]
  show ratPos.nn (A (A (A (A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M (qI k.2.2) (qI k.2.2)))
      (A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M (qI k.2.2) (qI k.2.2))))
      (A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M (qI k.2.2) (qI k.2.2))))
    (N (M (A (A (Open.RQ.absQ (qI k.1)) (Open.RQ.absQ (qI k.2.1))) (Open.RQ.absQ (qI k.2.2)))
      (A (A (Open.RQ.absQ (qI k.1)) (Open.RQ.absQ (qI k.2.1))) (Open.RQ.absQ (qI k.2.2))))))
  rw [← sq_abs (qI k.1), ← sq_abs (qI k.2.1), ← sq_abs (qI k.2.2)]
  generalize Open.RQ.absQ (qI k.1) = a
  generalize Open.RQ.absQ (qI k.2.1) = b
  generalize Open.RQ.absQ (qI k.2.2) = c
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq (A a (N b)))
    (ratPos.nn_sq (A a (N c)))) (ratPos.nn_sq (A b (N c))))

end SW1

#print axioms SW1.sw_nn
#print axioms SW1.abs_split
#print axioms SW1.sw_tri
#print axioms SW1.sq_abs
#print axioms SW1.sw_sq_ge
#print axioms SW1.sw_sq_le
