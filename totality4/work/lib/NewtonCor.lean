/-
  lib/NewtonCor.lean — T46 shared library: corollaries of Newton's inequalities (ordered commutative ring, any signs).

    esym_lc_all    e_k e_{k+2} ≤ e_{k+1}²  for every list                        (no sign condition)
    newton_nk      k + 1 ≤ n = |l|:  (k+2)(n−k) e_k e_{k+2} ≤ (k+1)(n−k−1) e_{k+1}²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonAll

namespace LibNewtonCor
open DetChain LibRing YMChain LibPascalLC LibNewton LibNewtonB LibNewtonRev LibNewtonAll

variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Unnormalized log-concavity of e_k for every list.** -/
theorem esym_lc_all (h10 : K.one ≠ K.zero) (l : List R) (k : Nat) :
    O.le (K.mul (esym K l k) (esym K l (k + 2))) (K.mul (esym K l (k + 1)) (esym K l (k + 1))) := by
  rcases Nat.lt_or_ge l.length (k + 1) with hlt | hge
  · -- e_{k+2} = 0 (and e_{k+1} too): both sides are 0·… and a square
    rw [esym_big K l (k + 2) (Nat.lt_trans hlt (Nat.lt_succ_self _))]
    exact congr_le K O (show K.zero = K.mul (esym K l k) K.zero by lib_ring) rfl (LibNewtonK2.sq_nn K O _)
  · obtain ⟨m, hm⟩ := LibNatSub.le_ex hge
    exact lc_of_ni K O h10 k m l (newton_all K O h10 k m l hm)

/-- **Newton's inequality in the (n, k) form**: for k + 1 ≤ n = |l|,
    (k+2)(n−k)·e_k e_{k+2} ≤ (k+1)(n−k−1)·e_{k+1}²   (index K = k + 1: (K+1)(n−K+1)e_{K−1}e_{K+1} ≤ K(n−K)e_K²). -/
theorem newton_nk (h10 : K.one ≠ K.zero) (l : List R) (k : Nat) (hk : k + 1 ≤ l.length) :
    O.le (K.mul (K.mul (castN K (k + 2)) (castN K (l.length - k))) (K.mul (esym K l k) (esym K l (k + 2))))
      (K.mul (K.mul (castN K (k + 1)) (castN K (l.length - k - 1))) (K.mul (esym K l (k + 1)) (esym K l (k + 1)))) := by
  obtain ⟨m, hm⟩ := LibNatSub.le_ex hk
  have h := newton_all K O h10 k m l hm
  unfold NI at h
  have e1 : l.length - k = m + 1 := by rw [hm, Nat.add_assoc, LibNatSub.add_sub_l, Nat.add_comm]
  rw [e1, LibNatSub.add_sub_r m 1]
  have hc := LibLCHeat.castN_nonneg K O (k + 1)
  have hne := LibNewtonK2.castN_succ_ne_zero K O h10 k
  apply O.pos_cancel _ _ (castN K (k + 1)) hc hne
  exact congr_le K O (by lib_ring) (by lib_ring) h

end LibNewtonCor

#print axioms LibNewtonCor.esym_lc_all
#print axioms LibNewtonCor.newton_nk
