/-
  lib/SinCosSeries.lean — T46 shared library: the cosine and sine partial sums (ordered field, 1 ≠ 0).
    cs x n                  Σ_{k<n} (−1)^k x^{2k}/(2k)!
    sn x n                  Σ_{k<n} (−1)^k x^{2k+1}/(2k+1)!
    fsum_even_le            c ≥ 0 ⇒ Σ_{k<n} c_{2k} ≤ Σ_{k<2n} c_k   (and the same for c_{2k+1})
    sgn_close               |c| ≤ b ⇒ |(−1)^k c| ≤ b
    cs_bound, sn_bound      |x| ≤ 1 ⇒ |cs x n|, |sn x n| ≤ 3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpBound
import lib.LeibnizTest

namespace LibSinCosSeries
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def cs (x : R) (n : Nat) : R := fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k))) n
def sn (x : R) (n : Nat) : R := fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k + 1))) n

theorem fsum_even_le (c : Nat → R) (hc : ∀ k, P.nn (c k)) : ∀ n,
    le K P (fsum K (fun k => c (2 * k)) n) (fsum K c (2 * n)) ∧ le K P (fsum K (fun k => c (2 * k + 1)) n) (fsum K c (2 * n))
  | 0 => ⟨le_refl K P _, le_refl K P _⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := fsum_even_le c hc n
    have e : fsum K c (2 * (n + 1)) = K.add (K.add (fsum K c (2 * n)) (c (2 * n))) (c (2 * n + 1)) := rfl
    constructor
    · show P.nn (sub K (fsum K c (2 * (n + 1))) (K.add (fsum K (fun k => c (2 * k)) n) (c (2 * n))))
      rw [e]
      have t := P.nn_add _ _ h1 (hc (2 * n + 1))
      rw [show K.add (sub K (fsum K c (2 * n)) (fsum K (fun k => c (2 * k)) n)) (c (2 * n + 1))
        = sub K (K.add (K.add (fsum K c (2 * n)) (c (2 * n))) (c (2 * n + 1)))
            (K.add (fsum K (fun k => c (2 * k)) n) (c (2 * n))) by unfold sub; lib_ring] at t
      exact t
    · show P.nn (sub K (fsum K c (2 * (n + 1))) (K.add (fsum K (fun k => c (2 * k + 1)) n) (c (2 * n + 1))))
      rw [e]
      have t := P.nn_add _ _ h2 (hc (2 * n))
      rw [show K.add (sub K (fsum K c (2 * n)) (fsum K (fun k => c (2 * k + 1)) n)) (c (2 * n))
        = sub K (K.add (K.add (fsum K c (2 * n)) (c (2 * n))) (c (2 * n + 1)))
            (K.add (fsum K (fun k => c (2 * k + 1)) n) (c (2 * n + 1))) by unfold sub; lib_ring] at t
      exact t

theorem sgn_close {b c : R} (h : Close K P b c K.zero) (k : Nat) : Close K P b (K.mul (sgn K k) c) K.zero := by
  cases sgn_cases K k with
  | inl e => rw [e, show K.mul K.one c = c by lib_ring]; exact h
  | inr e =>
    have t := close_neg K P h
    rw [e, show K.mul (K.neg K.one) c = K.neg c by lib_ring]
    rw [show K.neg K.zero = K.zero by lib_ring] at t
    exact t

theorem fsum_close (a b : Nat → R) (h : ∀ k, Close K P (b k) (a k) K.zero) :
    ∀ n, Close K P (fsum K b n) (fsum K a n) K.zero
  | 0 => close_refl K P P.nn_zero K.zero
  | n + 1 => by
    have c := close_add K P (fsum_close a b h n) (h n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at c
    exact c

theorem cb_nn (h10 : K.one ≠ K.zero) : ∀ k, P.nn (cb K P F k)
  | 0 => LibOF.nn_one K P
  | k + 1 => LibGeomCauchy.pw_nn K P (LibIVTRoot.hv_nn K P F h10) k

include h10 in
/-- **|cos-partial-sum| ≤ 3** on |x| ≤ 1. -/
theorem cs_bound {x : R} (hx : Close K P K.one x K.zero) (n : Nat) :
    Close K P (K.add K.one (two K)) (cs K P F x n) K.zero := by
  have c := fsum_close K P _ (fun k => cb K P F (2 * k))
    (fun k => sgn_close K P (et_x_bound K P F h10 hx (2 * k)) k) n
  exact close_mono K P (le_trans K P (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).1 (fsum_cb_le K P F h10 (2 * n))) c

include h10 in
/-- **|sin-partial-sum| ≤ 3** on |x| ≤ 1. -/
theorem sn_bound {x : R} (hx : Close K P K.one x K.zero) (n : Nat) :
    Close K P (K.add K.one (two K)) (sn K P F x n) K.zero := by
  have c := fsum_close K P _ (fun k => cb K P F (2 * k + 1))
    (fun k => sgn_close K P (et_x_bound K P F h10 hx (2 * k + 1)) k) n
  exact close_mono K P (le_trans K P (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).2 (fsum_cb_le K P F h10 (2 * n))) c

end LibSinCosSeries

#print axioms LibSinCosSeries.fsum_even_le
#print axioms LibSinCosSeries.sgn_close
#print axioms LibSinCosSeries.fsum_close
#print axioms LibSinCosSeries.cb_nn
#print axioms LibSinCosSeries.cs_bound
#print axioms LibSinCosSeries.sn_bound
