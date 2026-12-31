/-
  lib/CoefMinors.lean — T46 shared library, cycle 703 (G570): characteristic polynomial coefficient = sum of principal minors (any k, any n) — G466.

    det_neg       det_m(−A) = (−1)^m det_m A
    cnt_cons      |selL (n+1) (cons b g)| = |selL n g| + [b]
    SG_congr_cnt  SG n k only looks at F on f with exactly k true values
    c_minors      c_k(M) = Σ_{|S| = k} det M_S          (LibCharPolyC.c, det(I − xM) = Σ (−x)^k c_k)
  Lean 4 core only, no axioms.
-/
import lib.DegSubsets
import lib.CharPolyC

namespace LibCoefMinors
open DetChain LibRing LibSum LibDet LibRowSubsets LibPrincMinor LibDegSubsets

variable {R : Type} (K : CRing R)

theorem det_neg : ∀ (m : Nat) (A : Nat → Nat → R), det K m (LibCharCoef.neg K A) = K.mul (sg K m) (det K m A)
  | 0, _ => by show K.one = K.mul K.one K.one; lib_ring
  | m + 1, A => by
    show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.neg (A 0 j))) (det K m (LibCharCoef.neg K (minor A j)))) (rng (m + 1))
      = K.mul (K.mul (sg K m) (K.neg K.one)) (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K m (minor A j))) (rng (m + 1)))
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro j
    rw [det_neg m (minor A j)]
    show _ = K.mul (K.mul (sg K m) (K.neg K.one)) (K.mul (K.mul (sg K j) (A 0 j)) (det K m (minor A j)))
    generalize sg K m = s; generalize sg K j = t; generalize A 0 j = a; generalize det K m (minor A j) = d; lib_ring

theorem cnt_cons (b : Bool) (g : Nat → Bool) : ∀ n, lenL (selL (n + 1) (cons b g)) = lenL (selL n g) + cond b 1 0
  | 0 => by cases b <;> rfl
  | n + 1 => by
    show lenL (cond (g n) (appL (selL (n + 1) (cons b g)) [n + 1]) (selL (n + 1) (cons b g)))
      = lenL (cond (g n) (appL (selL n g) [n]) (selL n g)) + cond b 1 0
    cases g n with
    | true =>
      show lenL (appL _ [n + 1]) = lenL (appL _ [n]) + _
      rw [len_app1, len_app1, cnt_cons b g n]
      cases b <;> rfl
    | false => exact cnt_cons b g n

theorem SG_congr_cnt : ∀ (n k : Nat) (F G : (Nat → Bool) → R), (∀ f, lenL (selL n f) = k → F f = G f) → SG K n k F = SG K n k G
  | 0, 0, _, _, h => h _ rfl
  | 0, _ + 1, _, _, _ => rfl
  | n + 1, 0, F, G, h => SG_congr_cnt n 0 _ _ (fun g hg => h _ (by rw [cnt_cons, hg]; rfl))
  | n + 1, k + 1, F, G, h => by
    show K.add (SG K n (k + 1) _) (SG K n k _) = K.add (SG K n (k + 1) _) (SG K n k _)
    rw [SG_congr_cnt n (k + 1) _ _ (fun g hg => h _ (by rw [cnt_cons, hg]; rfl)),
      SG_congr_cnt n k _ _ (fun g hg => h _ (by rw [cnt_cons, hg]; rfl))]

/-- **Characteristic polynomial coefficient = sum of principal minors.** -/
theorem c_minors (k n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K k n M = SG K n k (fun f => PM K n f M) := by
  show K.mul (sg K k) (LibDetPoly.Dn K n (idM K) (LibCharCoef.neg K M) K.zero k) = _
  rw [D_mix]
  rw [SG_congr K n k _ _ (fun f => det_mix K n f (LibCharCoef.neg K M))]
  have hneg : ∀ f, lenL (selL n f) = k → PM K n f (LibCharCoef.neg K M) = K.mul (sg K k) (PM K n f M) := by
    intro f hf
    unfold PM
    rw [hf]
    exact det_neg K k _
  rw [SG_congr_cnt K n k _ _ hneg, SG_mul]
  have sq := sg_sq K k
  generalize SG K n k (fun f => PM K n f M) = X
  rw [show K.mul (sg K k) (K.mul (sg K k) X) = K.mul (K.mul (sg K k) (sg K k)) X by generalize sg K k = s; lib_ring, sq]
  lib_ring

end LibCoefMinors

#print axioms LibCoefMinors.det_neg
#print axioms LibCoefMinors.SG_congr_cnt
#print axioms LibCoefMinors.c_minors

#print axioms LibCoefMinors.cnt_cons
