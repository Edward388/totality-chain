/-
  lib/ExpLip.lean — T46 shared library: the exponential partial sums are 3-Lipschitz on |x| ≤ 1
  (ordered field, 1 ≠ 0).
    et_pw                   x^k/k! = x^k · (1/k!)
    ce_succ                 (k+1) · 1/(k+1)! = 1/k!
    fsum_ce                 Σ_{k<n+1} k/k! = Σ_{k<n} 1/k!
    es_lip_sum              |x|, |y| ≤ 1, |x − y| ≤ d ⇒ |es x n − es y n| ≤ d Σ_{k<n} k/k!
    es_lip                  … ≤ 3 d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowDiff

namespace LibExpLip
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibSConvPoly LibExpBound LibPowDiff

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem et_pw (x : R) : ∀ k, et K P F x k = K.mul (LibGeomCauchy.pw K x k) (et K P F K.one k)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | k + 1 => by
    show K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))
      = K.mul (K.mul (LibGeomCauchy.pw K x k) x) (K.mul (K.mul (et K P F K.one k) K.one) (F.inv (castN K (k + 1))))
    rw [et_pw x k]; lib_ring

/-- c_k = k · (1/k!). -/
def ce (k : Nat) : R := K.mul (castN K k) (et K P F K.one k)

include h10 in
theorem ce_succ (k : Nat) : ce K P F (k + 1) = et K P F K.one k := by
  have mi := F.mul_inv (castN K (k + 1)) (castN_ne K P F h10 k)
  show K.mul (castN K (k + 1)) (K.mul (K.mul (et K P F K.one k) K.one) (F.inv (castN K (k + 1)))) = _
  lib_lc K [mi] [et K P F K.one k]

include h10 in
theorem fsum_ce : ∀ n, fsum K (ce K P F) (n + 1) = es K P F K.one n
  | 0 => by show K.add K.zero (K.mul K.zero (et K P F K.one 0)) = K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K (ce K P F) (n + 1)) (ce K P F (n + 1)) = K.add (es K P F K.one n) (et K P F K.one n)
    rw [fsum_ce n, ce_succ K P F h10 n]

include F h10 in
theorem et_diff_close {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (k : Nat) :
    Close K P (K.mul d (ce K P F k)) (et K P F x k) (et K P F y k) := by
  apply close_of_sub K P
  rw [et_pw K P F x k, et_pw K P F y k,
    show sub K (K.mul (LibGeomCauchy.pw K x k) (et K P F K.one k)) (K.mul (LibGeomCauchy.pw K y k) (et K P F K.one k))
      = K.mul (sub K (LibGeomCauchy.pw K x k) (LibGeomCauchy.pw K y k)) (et K P F K.one k) by unfold sub; lib_ring]
  have hn := et_one_nn K P F h10 k
  have c1 : Close K P (et K P F K.one k) (et K P F K.one k) K.zero := by
    constructor
    · show P.nn (sub K (et K P F K.one k) (sub K (et K P F K.one k) K.zero))
      rw [show sub K (et K P F K.one k) (sub K (et K P F K.one k) K.zero) = K.zero by unfold sub; lib_ring]
      exact P.nn_zero
    · show P.nn (sub K (et K P F K.one k) (sub K K.zero (et K P F K.one k)))
      rw [show sub K (et K P F K.one k) (sub K K.zero (et K P F K.one k))
        = K.add (et K P F K.one k) (et K P F K.one k) by unfold sub; lib_ring]
      exact P.nn_add _ _ hn hn
  have c := close_mul K P F h10 (close_sub K P (pow_diff_bound K P F h10 hx hy hd k)) c1
  rw [show K.mul (K.mul d (castN K k)) (et K P F K.one k) = K.mul d (ce K P F k) by unfold ce; lib_ring] at c
  exact c

include F h10 in
theorem es_lip_sum {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) : ∀ n, Close K P (K.mul d (fsum K (ce K P F) n)) (es K P F x n) (es K P F y n)
  | 0 => by
    show Close K P (K.mul d K.zero) K.zero K.zero
    rw [show K.mul d K.zero = K.zero by lib_ring]; exact close_refl K P P.nn_zero K.zero
  | n + 1 => by
    have c := close_add K P (es_lip_sum hx hy hd n) (et_diff_close K P F h10 hx hy hd n)
    show Close K P (K.mul d (K.add (fsum K (ce K P F) n) (ce K P F n))) _ _
    rw [show K.mul d (K.add (fsum K (ce K P F) n) (ce K P F n))
      = K.add (K.mul d (fsum K (ce K P F) n)) (K.mul d (ce K P F n)) by lib_ring]
    exact c

include h10 in
theorem fsum_ce_le : ∀ n, le K P (fsum K (ce K P F) n) (K.add K.one (two K))
  | 0 => by
    show P.nn (sub K (K.add K.one (two K)) K.zero)
    rw [show sub K (K.add K.one (two K)) K.zero = K.add K.one (two K) by unfold sub; lib_ring]
    exact P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)
  | n + 1 => by
    rw [fsum_ce K P F h10 n]
    have b := (es_bound K P F h10 (close_one_one K P) n).1
    show P.nn (sub K (K.add K.one (two K)) (es K P F K.one n))
    rw [show sub K (K.add K.one (two K)) (es K P F K.one n)
      = sub K (K.add K.one (two K)) (sub K (es K P F K.one n) K.zero) by unfold sub; lib_ring]
    exact b

include F h10 in
/-- **The exponential partial sums are 3-Lipschitz on |x| ≤ 1.** -/
theorem es_lip {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (n : Nat) :
    Close K P (K.mul d (K.add K.one (two K))) (es K P F x n) (es K P F y n) := by
  have hdn : P.nn d := by
    apply LibCauchy.nn_of_two K P F h10
    have t := P.nn_add _ _ hd.1 hd.2
    rw [show K.add (sub K d (sub K x y)) (sub K d (sub K y x)) = K.add d d by unfold sub; lib_ring] at t
    exact t
  exact close_mono K P (le_mul_left K P hdn (fsum_ce_le K P F h10 n)) (es_lip_sum K P F h10 hx hy hd n)

end LibExpLip

#print axioms LibExpLip.et_pw
#print axioms LibExpLip.ce_succ
#print axioms LibExpLip.fsum_ce
#print axioms LibExpLip.et_diff_close
#print axioms LibExpLip.es_lip_sum
#print axioms LibExpLip.fsum_ce_le
#print axioms LibExpLip.es_lip
