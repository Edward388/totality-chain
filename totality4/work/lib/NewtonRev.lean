/-
  lib/NewtonRev.lean — T46 shared library: Newton's inequality at k gives it at n − k (no division).

    NI j m l      Newton's inequality at k = j + 1 for a list of length n = j + 1 + m:
                    (j+1)(j+2)(m+1)·e_j e_{j+2} ≤ (j+1)²m·e_{j+1}²
    mul_ne        a ≠ 0, b ≠ 0 ⇒ ab ≠ 0 (ordered ring)
    rev_ne        Π x ≠ 0 and NI j (m'+1) at the omit-one list u ⇒ NI m' (j+1) at x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymRev
import lib.NewtonK2Dual
import lib.LCHeat

namespace LibNewtonRev
open DetChain LibRing YMChain LibNewton LibNewtonB LibNewtonLast LibNewtonK2 LibEsymRev LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def NI (j m : Nat) (l : List R) : Prop :=
  O.le (K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 2))) (castN K (m + 1))) (K.mul (esym K l j) (esym K l (j + 2))))
    (K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (castN K m)) (K.mul (esym K l (j + 1)) (esym K l (j + 1))))

include O in
theorem mul_ne (a b : R) (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro e
  have e2 : K.mul (K.mul a a) (K.mul b b) = K.zero := by
    rw [show K.mul (K.mul a a) (K.mul b b) = K.mul (K.mul a b) (K.mul a b) by lib_ring, e]; lib_ring
  exact LibNewtonK2Dual.sq_ne_zero K O b hb
    (O.pos_mul_eq_zero _ _ (sq_nn K O a) (LibNewtonK2Dual.sq_ne_zero K O a ha) e2)

include O in
theorem pw_ne (a : R) (h10 : K.one ≠ K.zero) (ha : a ≠ K.zero) : ∀ n, pw K a n ≠ K.zero
  | 0 => h10
  | n + 1 => mul_ne K O _ _ (pw_ne a h10 ha n) ha

/-- Cancel a positive factor c and multiply by a nonnegative d. -/
theorem cancel_scale (c d A B : R) (hc0 : O.le K.zero c) (hc : c ≠ K.zero) (hd : O.le K.zero d)
    (h : O.le (K.mul c A) (K.mul c B)) : O.le (K.mul d A) (K.mul d B) := by
  have h1 : O.le A B := O.pos_cancel A B c hc0 hc (congr_le K O (by lib_ring) (by lib_ring) h)
  exact congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right A B d h1 hd)

/-- **Reversal.** -/
theorem rev_ne (h10 : K.one ≠ K.zero) (j m' : Nat) (x : List R) (hlen : j + 1 + (m' + 1) = x.length)
    (hpr : pr K x ≠ K.zero) (h : NI K O j (m' + 1) (uu K x)) : NI K O m' (j + 1) x := by
  have e1 := esym_uu K x j (m' + 1) hlen
  have e2 := esym_uu K x (j + 1) m' ((Nat.succ_add (j + 1) m').trans hlen)
  unfold NI at h ⊢
  rw [e1, e2] at h
  have hm := LibLCHeat.castN_nonneg K O (m' + 1)
  cases j with
  | zero =>
    rw [esym_zero] at h
    have ht : esym K x (m' + 2) = pr K x := by
      have : m' + 2 = x.length := (show m' + 2 = 0 + 1 + (m' + 1) by rw [Nat.zero_add, Nat.add_comm 1 (m' + 1)]).trans hlen
      rw [this]; exact esym_top K x
    rw [ht]
    have h' := O.mul_le_mul_right _ _ (castN K (m' + 1)) h hm
    change O.le (K.mul (K.mul (K.mul (K.mul (K.add K.one K.zero) (K.add K.one (K.add K.one K.zero))) (K.add K.one (castN K (m' + 1))))
        (K.mul K.one (K.mul (K.mul K.one (pr K x)) (esym K x m')))) (castN K (m' + 1)))
      (K.mul (K.mul (K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) (castN K (m' + 1)))
        (K.mul (K.mul K.one (esym K x (m' + 1))) (K.mul K.one (esym K x (m' + 1))))) (castN K (m' + 1))) at h'
    change O.le (K.mul (K.mul (K.mul (castN K (m' + 1)) (K.add K.one (castN K (m' + 1)))) (K.add K.one (K.add K.one K.zero)))
        (K.mul (esym K x m') (pr K x)))
      (K.mul (K.mul (K.mul (castN K (m' + 1)) (castN K (m' + 1))) (K.add K.one K.zero)) (K.mul (esym K x (m' + 1)) (esym K x (m' + 1))))
    exact congr_le K O (by lib_ring) (by lib_ring) h'
  | succ j'' =>
    have e0 := esym_uu K x j'' (m' + 2) ((Nat.succ_add (j'' + 1) (m' + 1)).symm.trans hlen)
    rw [e0] at h
    let P := pw K (pr K x) (j'' + 1)
    have hP : P ≠ K.zero := pw_ne K O _ h10 hpr _
    have hc := LibNewtonK2.castN_succ_ne_zero K O h10 (j'' + 1)
    have hc0 := LibLCHeat.castN_nonneg K O (j'' + 2)
    let c := K.mul (K.mul P P) (castN K (j'' + 2))
    have hcpos : O.le K.zero c := O.mul_nonneg _ _ (sq_nn K O P) hc0
    have hcne : c ≠ K.zero := mul_ne K O _ _ (LibNewtonK2Dual.sq_ne_zero K O P hP) hc
    change O.le (K.mul (K.mul (K.mul (castN K (j'' + 2)) (K.add K.one (castN K (j'' + 2)))) (K.add K.one (castN K (m' + 1))))
        (K.mul (K.mul (pw K (pr K x) j'') (esym K x (m' + 2))) (K.mul (K.mul (K.mul (pw K (pr K x) j'') (pr K x)) (pr K x)) (esym K x m'))))
      (K.mul (K.mul (K.mul (castN K (j'' + 2)) (castN K (j'' + 2))) (castN K (m' + 1)))
        (K.mul (K.mul (K.mul (pw K (pr K x) j'') (pr K x)) (esym K x (m' + 1))) (K.mul (K.mul (pw K (pr K x) j'') (pr K x)) (esym K x (m' + 1))))) at h
    have hAB := cancel_scale K O c (castN K (m' + 1))
      (K.mul (K.mul (K.add K.one (castN K (j'' + 2))) (K.add K.one (castN K (m' + 1)))) (K.mul (esym K x m') (esym K x (m' + 2))))
      (K.mul (K.mul (castN K (j'' + 2)) (castN K (m' + 1))) (K.mul (esym K x (m' + 1)) (esym K x (m' + 1))))
      hcpos hcne hm (congr_le K O (by show _ = K.mul (K.mul (K.mul (K.mul (pw K (pr K x) j'') (pr K x)) (K.mul (pw K (pr K x) j'') (pr K x))) (castN K (j'' + 2))) _; lib_ring)
        (by show _ = K.mul (K.mul (K.mul (K.mul (pw K (pr K x) j'') (pr K x)) (K.mul (pw K (pr K x) j'') (pr K x))) (castN K (j'' + 2))) _; lib_ring) h)
    change O.le (K.mul (K.mul (K.mul (castN K (m' + 1)) (K.add K.one (castN K (m' + 1)))) (K.add K.one (castN K (j'' + 2))))
        (K.mul (esym K x m') (esym K x (m' + 2))))
      (K.mul (K.mul (K.mul (castN K (m' + 1)) (castN K (m' + 1))) (castN K (j'' + 2))) (K.mul (esym K x (m' + 1)) (esym K x (m' + 1))))
    exact congr_le K O (by lib_ring) (by lib_ring) hAB

end LibNewtonRev

#print axioms LibNewtonRev.mul_ne
#print axioms LibNewtonRev.rev_ne

#print axioms LibNewtonRev.pw_ne
#print axioms LibNewtonRev.cancel_scale
