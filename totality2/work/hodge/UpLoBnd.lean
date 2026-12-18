/-
  hodge/UpLoBnd.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, bounds from the wedge, part 1): with the
  wedge W = (Rw, -Iw) of hodge/UpLoW (Rw = D - 2m dot, Iw = 2m cr) and 2(Rw^2 + Iw^2) <= 16 f^2
  (hodge/UpLoAng.ul_ang):
    rw_bnd     |Rw| <= 3f and |Iw| <= 3f
    mu_bnd     mu = 1 - m <= 3f (hodge/UpLoL1.l1_dot: Rw + |Iw| - 2 mu = 2 (s2 - m dot + m |cr|) >= 0)
    u_bnd      |2 s2 (m a - c)| <= 9f and |2 s2 (m b - d)| <= 9f, from 2 s2 (m a - c) = X c - Iw d and
               2 s2 (m b - d) = X d + Iw c with X = 2 mu - Rw (hodge/UpLoDec)
  Here q = (a, b), q' = (c, d), m = |c| + |d| <= 1, s2 = c^2 + d^2, dot = a c + b d, cr = b c - a d.
  Lean 4 core plus hodge/UpLoAbs, hodge/UpLoW, hodge/InjUp3. Proofs by hand.
-/
import hodge.UpLoAbs
import hodge.UpLoW
import hodge.InjUp3
import hodge.LoPoint

namespace UpLoBnd
open Open.HodgeF LibRat Open.RQ LibRing PpLip LoClamp UpLoAbs UpLoW QAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "k2" => A ratR.one ratR.one
local notation "k3" => A (A ratR.one ratR.one) ratR.one

/-- c^2 + d^2. -/
def s2 (c d : Q) : Q := A (M c c) (M d d)
/-- a c + b d. -/
def dt (a b c d : Q) : Q := A (M a c) (M b d)
/-- b c - a d. -/
def cr (a b c d : Q) : Q := A (M b c) (N (M a d))

/-- **The two wedge parts are at most 3f.** -/
theorem rw_bnd (Rw Iw f : Q) (hf : ratPos.nn f)
    (h : ratPos.nn (A (M (A (A (A k2 k2) (A k2 k2)) (A (A k2 k2) (A k2 k2))) (M f f))
      (N (M k2 (A (M Rw Rw) (M Iw Iw)))))) :
    Bnd (M k3 f) Rw ∧ Bnd (M k3 f) Iw := by
  have h3 : ratPos.nn (M k3 f) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ two_nn ex_one_nn) hf
  refine ⟨InjUp3.bnd_of_sq Rw _ h3 ?_, InjUp3.bnd_of_sq Iw _ h3 ?_⟩
  · exact cancel_pos _ _ two_nn two_ne'
      (nn_eq (by lib_ring : M k2 (A (M (M k3 f) (M k3 f)) (N (M Rw Rw)))
          = A (A (A (M (A (A (A k2 k2) (A k2 k2)) (A (A k2 k2) (A k2 k2))) (M f f))
            (N (M k2 (A (M Rw Rw) (M Iw Iw))))) (M k2 (M f f))) (M k2 (M Iw Iw)))
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ h (ratPos.nn_mul _ _ two_nn (ratPos.nn_sq f)))
          (ratPos.nn_mul _ _ two_nn (ratPos.nn_sq Iw))))
  · exact cancel_pos _ _ two_nn two_ne'
      (nn_eq (by lib_ring : M k2 (A (M (M k3 f) (M k3 f)) (N (M Iw Iw)))
          = A (A (A (M (A (A (A k2 k2) (A k2 k2)) (A (A k2 k2) (A k2 k2))) (M f f))
            (N (M k2 (A (M Rw Rw) (M Iw Iw))))) (M k2 (M f f))) (M k2 (M Rw Rw)))
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ h (ratPos.nn_mul _ _ two_nn (ratPos.nn_sq f)))
          (ratPos.nn_mul _ _ two_nn (ratPos.nn_sq Rw))))

/-- **mu = 1 - m is at most 3f.** -/
theorem mu_bnd (a b c d m f : Q) (hf : ratPos.nn f) (hm0 : ratPos.nn m) (hm1 : ratPos.nn (A ratR.one (N m)))
    (l1 : ratPos.nn (A (A (s2 c d) (M m (absQ (cr a b c d)))) (N (M m (dt a b c d)))))
    (hR : Bnd (M k3 f) (A (dl c d m) (N (M (A m m) (dt a b c d)))))
    (hI : Bnd (M k3 f) (M (A m m) (cr a b c d))) :
    Bnd (M k3 f) (A ratR.one (N m)) := by
  have hI' := abs_of_bnd _ _ hI
  rw [LoPoint.abs_mul (A m m) _ (ratPos.nn_add _ _ hm0 hm0)] at hI'
  have h3 : ratPos.nn (M k3 f) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ two_nn ex_one_nn) hf
  refine ⟨cancel_pos _ _ two_nn two_ne' ?_, ratPos.nn_add _ _ h3 hm1⟩
  have e : M k2 (A (M k3 f) (N (A ratR.one (N m))))
      = A (A (A (M k3 f) (N (A (dl c d m) (N (M (A m m) (dt a b c d))))))
          (A (M k3 f) (N (M (A m m) (absQ (cr a b c d))))))
        (M k2 (A (A (s2 c d) (M m (absQ (cr a b c d)))) (N (M m (dt a b c d))))) := by
    unfold dl s2
    generalize absQ (cr a b c d) = pk
    generalize dt a b c d = t
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hR.1 hI') (ratPos.nn_mul _ _ two_nn l1)

/-- **2 s2 (m a - c) and 2 s2 (m b - d) are at most 9f.** -/
theorem u_bnd (a b c d m f : Q) (hf : ratPos.nn f) (hm : m = A (absQ c) (absQ d))
    (hm1 : ratPos.nn (A ratR.one (N m)))
    (hmu : Bnd (M k3 f) (A ratR.one (N m)))
    (hR : Bnd (M k3 f) (A (dl c d m) (N (M (A m m) (dt a b c d)))))
    (hI : Bnd (M k3 f) (M (A m m) (cr a b c d))) :
    Bnd (M (A (A k3 k3) k3) f) (M (A (s2 c d) (s2 c d)) (A (M m a) (N c))) ∧
    Bnd (M (A (A k3 k3) k3) f) (M (A (s2 c d) (s2 c d)) (A (M m b) (N d))) := by
  have hX : Bnd (A (A (M k3 f) (M k3 f)) (M k3 f))
      (A (A (A ratR.one (N m)) (A ratR.one (N m))) (N (A (dl c d m) (N (M (A m m) (dt a b c d)))))) :=
    bnd_add _ _ _ _ (bnd_add _ _ _ _ hmu hmu) (bnd_neg _ _ _ rfl hR)
  have hca := abs_nn c
  have hda := abs_nn d
  have h3 : ratPos.nn (M k3 f) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ two_nn ex_one_nn) hf
  have hmono : ∀ u v : Q, ratPos.nn u → ratPos.nn v → A u v = m →
      ratPos.nn (A (M (A (A k3 k3) k3) f)
        (N (A (M (A (A (M k3 f) (M k3 f)) (M k3 f)) u) (M (M k3 f) v)))) := by
    intro u v hu hv huv
    have e : A (M (A (A k3 k3) k3) f) (N (A (M (A (A (M k3 f) (M k3 f)) (M k3 f)) u) (M (M k3 f) v)))
        = A (M (M (A (A k3 k3) k3) f) (A ratR.one (N (A u v)))) (M (M (A k3 k3) f) v) := by lib_ring
    rw [e, huv]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ two_nn ex_one_nn) (ratPos.nn_add _ _ two_nn ex_one_nn))
        (ratPos.nn_add _ _ two_nn ex_one_nn)) hf) hm1)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ two_nn ex_one_nn)
        (ratPos.nn_add _ _ two_nn ex_one_nn)) hf) hv)
  refine ⟨?_, ?_⟩
  · have hb := bnd_add _ _ _ _ (bnd_mul _ _ _ _ hX (bnd_abs c)) (bnd_neg _ _ _ rfl (bnd_mul _ _ _ _ hI (bnd_abs d)))
    have e : M (A (s2 c d) (s2 c d)) (A (M m a) (N c))
        = A (M (A (A (A ratR.one (N m)) (A ratR.one (N m))) (N (A (dl c d m) (N (M (A m m) (dt a b c d)))))) c)
          (N (M (M (A m m) (cr a b c d)) d)) := by
      unfold s2 dl dt cr
      lib_ring
    rw [e]
    exact bnd_mono _ _ _ hb (hmono _ _ hca hda hm.symm)
  · have hb := bnd_add _ _ _ _ (bnd_mul _ _ _ _ hX (bnd_abs d)) (bnd_mul _ _ _ _ hI (bnd_abs c))
    have e : M (A (s2 c d) (s2 c d)) (A (M m b) (N d))
        = A (M (A (A (A ratR.one (N m)) (A ratR.one (N m))) (N (A (dl c d m) (N (M (A m m) (dt a b c d)))))) d)
          (M (M (A m m) (cr a b c d)) c) := by
      unfold s2 dl dt cr
      lib_ring
    rw [e]
    have e2 : A (absQ c) (absQ d) = A (absQ d) (absQ c) := by lib_ring
    exact bnd_mono _ _ _ hb (hmono _ _ hda hca (e2.symm.trans hm.symm))

end UpLoBnd

#print axioms UpLoBnd.s2
#print axioms UpLoBnd.dt
#print axioms UpLoBnd.cr
#print axioms UpLoBnd.rw_bnd
#print axioms UpLoBnd.mu_bnd
#print axioms UpLoBnd.u_bnd
