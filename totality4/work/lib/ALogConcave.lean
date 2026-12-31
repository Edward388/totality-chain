/-
  lib/ALogConcave.lean — T46 shared library (G992–G993): "a-log-concavity" of X_k = (k+1)a_k versus log-concavity of a.

    alc_identity   (k+1)(k+3)·X_{k+1}² − (k+2)²·X_k X_{k+2} = (k+1)(k+2)²(k+3)·(a_{k+1}² − a_k a_{k+2})      (any commutative ring)
    alc_of_lc      (ordered ring) a_k a_{k+2} ≤ a_{k+1}² ⇒ (k+2)² X_k X_{k+2} ≤ (k+1)(k+3) X_{k+1}²
    lc_of_alc      (ordered ring, 1 ≠ 0) the converse
  (agent3 T45 G44 (A): the weighted condition LC_k = k(k+2)X_k² − (k+1)²X_{k−1}X_{k+1} ≥ 0 is plain log-concavity of X_k/(k+1).)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCHeat

namespace LibALogConcave
open DetChain LibRing YMChain LibLCSpread LibLCHeat LibLCConv

variable {R : Type} (K : CRing R)

/-- X_k = (k+1) a_k. -/
def Xs (a : Nat → R) (k : Nat) : R := K.mul (castN K (k + 1)) (a k)

theorem alc_poly (c a0 a1 a2 : R) :
    K.add (K.mul (K.mul (K.add K.one c) (K.add K.one (K.add K.one (K.add K.one c)))) (K.mul (K.mul (K.add K.one (K.add K.one c)) a1) (K.mul (K.add K.one (K.add K.one c)) a1)))
      (K.neg (K.mul (K.mul (K.add K.one (K.add K.one c)) (K.add K.one (K.add K.one c))) (K.mul (K.mul (K.add K.one c) a0) (K.mul (K.add K.one (K.add K.one (K.add K.one c))) a2))))
    = K.mul (K.mul (K.mul (K.add K.one c) (K.mul (K.add K.one (K.add K.one c)) (K.add K.one (K.add K.one c)))) (K.add K.one (K.add K.one (K.add K.one c)))) (K.add (K.mul a1 a1) (K.neg (K.mul a0 a2))) := by
  lib_ring

theorem alc_identity (a : Nat → R) (k : Nat) :
    sub K (K.mul (K.mul (castN K (k + 1)) (castN K (k + 3))) (K.mul (Xs K a (k + 1)) (Xs K a (k + 1))))
        (K.mul (K.mul (castN K (k + 2)) (castN K (k + 2))) (K.mul (Xs K a k) (Xs K a (k + 2))))
      = K.mul (K.mul (K.mul (castN K (k + 1)) (K.mul (castN K (k + 2)) (castN K (k + 2)))) (castN K (k + 3)))
          (sub K (K.mul (a (k + 1)) (a (k + 1))) (K.mul (a k) (a (k + 2)))) :=
  alc_poly K (castN K k) (a k) (a (k + 1)) (a (k + 2))

variable (O : ORing K)

theorem w_nonneg (k : Nat) : O.le K.zero (K.mul (K.mul (castN K (k + 1)) (K.mul (castN K (k + 2)) (castN K (k + 2)))) (castN K (k + 3))) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ (castN_nonneg K O _) (O.mul_nonneg _ _ (castN_nonneg K O _) (castN_nonneg K O _))) (castN_nonneg K O _)

theorem alc_of_lc (a : Nat → R) (k : Nat) (h : O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    O.le (K.mul (K.mul (castN K (k + 2)) (castN K (k + 2))) (K.mul (Xs K a k) (Xs K a (k + 2))))
      (K.mul (K.mul (castN K (k + 1)) (castN K (k + 3))) (K.mul (Xs K a (k + 1)) (Xs K a (k + 1)))) := by
  apply le_of_sub_nonneg K O
  rw [alc_identity]
  exact O.mul_nonneg _ _ (w_nonneg K O k) (sub_nonneg_of_le K O _ _ h)

theorem lc_of_alc (h10 : K.one ≠ K.zero) (a : Nat → R) (k : Nat)
    (h : O.le (K.mul (K.mul (castN K (k + 2)) (castN K (k + 2))) (K.mul (Xs K a k) (Xs K a (k + 2))))
      (K.mul (K.mul (castN K (k + 1)) (castN K (k + 3))) (K.mul (Xs K a (k + 1)) (Xs K a (k + 1))))) :
    O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))) := by
  have hs := sub_nonneg_of_le K O _ _ h
  rw [alc_identity] at hs
  have hw : Pos K O (K.mul (K.mul (castN K (k + 1)) (K.mul (castN K (k + 2)) (castN K (k + 2)))) (castN K (k + 3))) := by
    have p1 := castN_succ_pos K O h10 k
    have p2 := castN_succ_pos K O h10 (k + 1)
    have p3 := castN_succ_pos K O h10 (k + 2)
    have m1 : Pos K O (K.mul (castN K (k + 2)) (castN K (k + 2))) :=
      ⟨O.mul_nonneg _ _ p2.1 p2.1, fun e => p2.2 (O.pos_mul_eq_zero _ _ p2.1 p2.2 e)⟩
    have m2 : Pos K O (K.mul (castN K (k + 1)) (K.mul (castN K (k + 2)) (castN K (k + 2)))) :=
      ⟨O.mul_nonneg _ _ p1.1 m1.1, fun e => m1.2 (O.pos_mul_eq_zero _ _ p1.1 p1.2 e)⟩
    exact ⟨O.mul_nonneg _ _ m2.1 p3.1, fun e => p3.2 (O.pos_mul_eq_zero _ _ m2.1 m2.2 e)⟩
  apply le_of_sub_nonneg K O
  apply O.pos_cancel _ _ _ hw.1 hw.2
  rw [show K.mul K.zero (K.mul (K.mul (castN K (k + 1)) (K.mul (castN K (k + 2)) (castN K (k + 2)))) (castN K (k + 3))) = K.zero by lib_ring, K.mul_comm]
  exact hs

end LibALogConcave

#print axioms LibALogConcave.alc_identity
#print axioms LibALogConcave.alc_of_lc
#print axioms LibALogConcave.lc_of_alc

#print axioms LibALogConcave.alc_poly
#print axioms LibALogConcave.w_nonneg
