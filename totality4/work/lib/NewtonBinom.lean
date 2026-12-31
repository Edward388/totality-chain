/-
  lib/NewtonBinom.lean — T46 shared library: Newton's inequality in the normalized (binomial) form.

    absorb_ring    n = j + 1 + m:  C(n, j+1)·(j+1) = (m+1)·C(n, j)   in any ring (castN)
    newton_binom   C(n, j+1)²·e_j e_{j+2} ≤ C(n, j)·C(n, j+2)·e_{j+1}²      (E_j E_{j+2} ≤ E_{j+1}², E_k = e_k / C(n,k))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonAll
import lib.CentralBinom
import lib.RingZ

namespace LibNewtonBinom
open DetChain LibRing YMChain LibPascalLC LibNewton LibNewtonRev LibNewtonAll LibBinom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem nn_add_one {a : R} (ha : O.le K.zero a) : O.le K.zero (K.add K.one a) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) ha)

/-- C(n, j+1)·(j+1) = (m+1)·C(n, j) for n = j + 1 + m. -/
theorem absorb_ring (j m : Nat) :
    K.mul (castN K (C (j + 1 + m) (j + 1))) (castN K (j + 1)) = K.mul (castN K (m + 1)) (castN K (C (j + 1 + m) j)) := by
  have h := congrArg (castN K) (LibCentralBinom.absorb_sub (j + 1 + m) j)
  rw [LibRingZ.castN_add', LibRingZ.castN_mul', LibRingZ.castN_mul', LibRingZ.castN_mul',
    show j + 1 + m + 1 = (j + 1) + (m + 1) from rfl, LibRingZ.castN_add' K (j + 1) (m + 1)] at h
  lib_lc K [h] [K.one]

/-- **Newton, binomial form**: C(n,j+1)² e_j e_{j+2} ≤ C(n,j) C(n,j+2) e_{j+1}², n = |l|. -/
theorem newton_binom (h10 : K.one ≠ K.zero) (j m : Nat) (l : List R) (hl : l.length = j + 1 + m) :
    O.le (K.mul (K.mul (castN K (C l.length (j + 1))) (castN K (C l.length (j + 1)))) (K.mul (esym K l j) (esym K l (j + 2))))
      (K.mul (K.mul (castN K (C l.length j)) (castN K (C l.length (j + 2)))) (K.mul (esym K l (j + 1)) (esym K l (j + 1)))) := by
  have hN := newton_all K O h10 j m l hl
  unfold NI at hN
  rw [hl]
  cases m with
  | zero =>
    -- n = j + 1: C(n, j+2) = 0 and e_{j+2} = 0
    rw [LibNewtonB.esym_big K l (j + 2) (by rw [hl]; exact Nat.lt_succ_self _)]
    have hC : C (j + 1 + 0) (j + 2) = 0 := LibBinom.C_gt (j + 1) 0
    rw [hC]
    exact congr_le K O (show K.zero = K.mul _ (K.mul (esym K l j) K.zero) by lib_ring)
      (show K.zero = K.mul (K.mul _ (castN K 0)) _ by show K.zero = K.mul (K.mul _ K.zero) _; lib_ring) (O.le_refl _)
  | succ m' =>
    have ia := absorb_ring K j (m' + 1)
    have ic := absorb_ring K (j + 1) m'
    rw [show j + 1 + 1 + m' = j + 1 + (m' + 1) from (Nat.succ_add (j + 1) m')] at ic
    -- abbreviations
    change K.mul (castN K (C (j + 1 + (m' + 1)) (j + 1))) (castN K (j + 1))
      = K.mul (K.add K.one (castN K (m' + 1))) (castN K (C (j + 1 + (m' + 1)) j)) at ia
    change K.mul (castN K (C (j + 1 + (m' + 1)) (j + 2))) (K.add K.one (castN K (j + 1)))
      = K.mul (castN K (m' + 1)) (castN K (C (j + 1 + (m' + 1)) (j + 1))) at ic
    change O.le (K.mul (K.mul (K.mul (castN K (j + 1)) (K.add K.one (castN K (j + 1)))) (K.add K.one (castN K (m' + 1))))
        (K.mul (esym K l j) (esym K l (j + 2))))
      (K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (castN K (m' + 1))) (K.mul (esym K l (j + 1)) (esym K l (j + 1)))) at hN
    generalize castN K (C (j + 1 + (m' + 1)) j) = a at ia ic ⊢
    generalize castN K (C (j + 1 + (m' + 1)) (j + 1)) = b at ia ic ⊢
    generalize castN K (C (j + 1 + (m' + 1)) (j + 2)) = c at ia ic ⊢
    have hA := LibLCHeat.castN_nonneg K O (j + 1)
    have hM := LibLCHeat.castN_nonneg K O (m' + 1)
    have hA0 := LibNewtonK2.castN_succ_ne_zero K O h10 j
    generalize castN K (j + 1) = A at ia ic hN hA hA0 ⊢
    generalize castN K (m' + 1) = M at ia ic hN hM ⊢
    generalize K.mul (esym K l j) (esym K l (j + 2)) = X at hN ⊢
    generalize K.mul (esym K l (j + 1)) (esym K l (j + 1)) = E2 at hN ⊢
    have h1 : O.le (K.mul (K.mul (K.mul (K.add K.one A) (K.add K.one M)) X) A) (K.mul (K.mul (K.mul A M) E2) A) :=
      congr_le K O (by lib_ring) (by lib_ring) hN
    have h1' := O.pos_cancel _ _ A hA hA0 h1
    have h2 := O.mul_le_mul_right _ _ (K.mul b b) h1' (LibNewtonK2.sq_nn K O b)
    have h1A : O.le K.zero (K.add K.one A) := nn_add_one K O hA
    have h1M : O.le K.zero (K.add K.one M) := nn_add_one K O hM
    have hne1 : K.add K.one A ≠ K.zero := LibPascalLC.add_ne_zero_nn K O _ _ (LibLCHeat.zero_le_one K O) hA h10
    have hne2 : K.add K.one M ≠ K.zero := LibPascalLC.add_ne_zero_nn K O _ _ (LibLCHeat.zero_le_one K O) hM h10
    apply O.pos_cancel _ _ (K.mul (K.add K.one A) (K.add K.one M)) (O.mul_nonneg _ _ h1A h1M) (mul_ne K O _ _ hne1 hne2)
    refine congr_le K O (by lib_ring) ?_ h2
    lib_lc K [ia, ic] [K.mul E2 (K.mul c (K.add K.one A)), K.neg (K.mul E2 (K.mul b A))]

end LibNewtonBinom

#print axioms LibNewtonBinom.absorb_ring
#print axioms LibNewtonBinom.newton_binom

#print axioms LibNewtonBinom.nn_add_one
