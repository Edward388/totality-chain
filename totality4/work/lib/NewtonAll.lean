/-
  lib/NewtonAll.lean — T46 shared library: Newton's inequalities for every n and every k (ordered commutative ring).

    pair_cert   (k+1)·[ (k+1)² m e_{k+1}² − (k+1)(k+2)(m+1) e_k e_{k+2} ] = (k+1)² Σ_{i<j}(x_i−x_j)² L_{k+1}(x∖{x_i,x_j})
                 in the form: RHS − LHS of NI = (k+1)·PS(TT·(k+2)(k+1)), with L_j = e_j² − e_{j−1}e_{j+1} = TT (j+2) (j+1)
    L_nonneg    Newton at (|o|, j) ⇒ e_j(o)² ≥ e_{j−1}(o) e_{j+1}(o)
    newton_all  for every list l with |l| = j + 1 + m:  (j+1)(j+2)(m+1) e_j e_{j+2} ≤ (j+1)² m e_{j+1}²
  No sign condition on the entries, no zero test. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TTSum
import lib.NewtonRev

namespace LibNewtonAll
open DetChain LibRing YMChain LibPascalLC LibNewton LibEsymRev LibTTFam LibPairSumL LibTTSum LibNewtonRev LibEsymTP2

variable {R : Type} (K : CRing R) (O : ORing K)

/-- The certificate: RHS − LHS of NI j m l equals (j+1)·PS(TT·(j+2)(j+1)). -/
theorem cert (j m : Nat) (l : List R) (hl : l.length = j + 1 + m) :
    K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (castN K m)) (K.mul (esym K l (j + 1)) (esym K l (j + 1)))
      = K.add (K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 2))) (castN K (m + 1))) (K.mul (esym K l j) (esym K l (j + 2))))
          (K.mul (castN K (j + 1)) (PS K (fun o => TT K o (j + 2) (j + 1)) l)) := by
  rw [PS_TT]
  unfold F
  rw [hl, LibRingZ.castN_add' K (j + 1) m]
  rw [show j + 2 + 1 = (j + 1) + 2 from rfl, show j + 1 + 2 = j + 3 from rfl, eh_esym K l (j + 1), show j + 2 + 2 = j + 4 from rfl,
    show j + 4 = (j + 2) + 2 from rfl, eh_esym K l (j + 2), show j + 1 + 1 = j + 2 from rfl, eh_esym K l j]
  show _ = K.add _ (K.mul (castN K (j + 1)) (K.add (K.mul (K.mul (castN K (j + 1)) (K.add (K.add (K.add (castN K (j + 1)) (castN K m)) K.one)
      (K.neg (K.add K.one (castN K (j + 1)))))) (K.mul (esym K l (j + 1)) (esym K l (j + 1))))
      (K.neg (K.mul (K.mul (K.add K.one (castN K (j + 1))) (K.add (K.add (K.add (castN K (j + 1)) (castN K m)) K.one) (K.neg (castN K (j + 1)))))
        (K.mul (esym K l j) (esym K l (j + 2)))))))
  show _ = K.add (K.mul (K.mul (K.mul (castN K (j + 1)) (K.add K.one (castN K (j + 1)))) (K.add K.one (castN K m))) _) _
  lib_ring

/-- Newton on a list gives the unnormalized Turán inequality e_{j}e_{j+2} ≤ e_{j+1}². -/
theorem lc_of_ni (h10 : K.one ≠ K.zero) (j m : Nat) (o : List R) (h : NI K O j m o) :
    O.le (K.mul (esym K o j) (esym K o (j + 2))) (K.mul (esym K o (j + 1)) (esym K o (j + 1))) := by
  unfold NI at h
  have hsq := LibNewtonK2.sq_nn K O (esym K o (j + 1))
  rcases O.le_total (K.mul (esym K o j) (esym K o (j + 2))) K.zero with hX | hX
  · exact O.le_trans _ _ _ hX hsq
  · let A := castN K (j + 1)
    let M := castN K m
    have hA := LibLCHeat.castN_nonneg K O (j + 1)
    have hM := LibLCHeat.castN_nonneg K O m
    have hA0 := LibNewtonK2.castN_succ_ne_zero K O h10 j
    have hA1 := LibNewtonK2.castN_succ_ne_zero K O h10 (j + 1)
    have hM1 := LibNewtonK2.castN_succ_ne_zero K O h10 m
    let c1 := K.mul (K.mul (castN K (j + 1)) (castN K (j + 2))) (castN K (m + 1))
    have hc0 : O.le K.zero c1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA (LibLCHeat.castN_nonneg K O _)) (LibLCHeat.castN_nonneg K O _)
    have hc : c1 ≠ K.zero := mul_ne K O _ _ (mul_ne K O _ _ hA0 hA1) hM1
    -- c2 e² ≤ c1 e² since c1 − c2 = A(A + M + 1) ≥ 0
    have hd : O.le K.zero (K.mul (K.mul A (K.add (K.add A M) K.one)) (K.mul (esym K o (j + 1)) (esym K o (j + 1)))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ hA (nn_add K O (nn_add K O hA hM) (LibLCHeat.zero_le_one K O))) hsq
    have h3 : O.le (K.mul (K.mul (esym K o j) (esym K o (j + 2))) c1)
        (K.add (K.mul (K.mul (K.mul A A) M) (K.mul (esym K o (j + 1)) (esym K o (j + 1)))) K.zero) :=
      congr_le K O (by lib_ring) (by lib_ring) h
    have h4 := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.mul (K.mul A A) M) (K.mul (esym K o (j + 1)) (esym K o (j + 1))))) hd
    have h5 : K.add (K.mul (K.mul (K.mul A A) M) (K.mul (esym K o (j + 1)) (esym K o (j + 1))))
        (K.mul (K.mul A (K.add (K.add A M) K.one)) (K.mul (esym K o (j + 1)) (esym K o (j + 1))))
        = K.mul (K.mul (esym K o (j + 1)) (esym K o (j + 1))) c1 := by
      show _ = K.mul _ (K.mul (K.mul (castN K (j + 1)) (K.add K.one (castN K (j + 1)))) (K.add K.one (castN K m)))
      lib_ring
    apply O.pos_cancel _ _ c1 hc0 hc
    exact O.le_trans _ _ _ h3 (O.le_trans _ _ _ h4 (congr_le K O rfl h5 (O.le_refl _)))

theorem TT0_nonneg (o : List R) : O.le K.zero (TT K o 2 1) := by
  unfold TT
  rw [eh_one, show (2 : Nat) = 0 + 2 from rfl, eh_esym K o 0, esym_zero]
  exact congr_le K O rfl (show K.one = K.add (K.mul K.one K.one) (K.neg (K.mul (eh K o (0 + 2 + 1)) K.zero)) by lib_ring)
    (LibLCHeat.zero_le_one K O)

theorem TT_nonneg_of (o : List R) (j : Nat)
    (h : O.le (K.mul (esym K o j) (esym K o (j + 2))) (K.mul (esym K o (j + 1)) (esym K o (j + 1)))) :
    O.le K.zero (TT K o (j + 3) (j + 2)) := by
  have e : TT K o (j + 3) (j + 2) = K.add (K.mul (esym K o (j + 1)) (esym K o (j + 1))) (K.neg (K.mul (esym K o j) (esym K o (j + 2)))) := by
    unfold TT
    rw [show j + 3 = (j + 1) + 2 from rfl, eh_esym K o (j + 1), show j + 1 + 2 + 1 = (j + 2) + 2 from rfl, eh_esym K o (j + 2),
      show j + 2 = j + 2 from rfl, eh_esym K o j]
    lib_ring
  rw [e]
  exact congr_le K O (show K.add (K.mul (esym K o j) (esym K o (j + 2))) (K.neg (K.mul (esym K o j) (esym K o (j + 2)))) = K.zero by lib_ring) rfl
    (O.add_le_add _ _ _ _ h (O.le_refl _))

theorem newton_aux (h10 : K.one ≠ K.zero) : ∀ (N : Nat) (l : List R), l.length ≤ N → ∀ j m, l.length = j + 1 + m → NI K O j m l
  | 0, l, hN, j, m, hl => absurd (hl ▸ hN) (fun h => Nat.not_succ_le_zero _ ((Nat.succ_add j m).symm ▸ h))
  | N + 1, l, hN, j, m, hl => by
    have hc := cert K j m l hl
    have hPS : O.le K.zero (PS K (fun o => TT K o (j + 2) (j + 1)) l) := by
      apply PS_nonneg K O l
      intro o ho
      have hoN : o.length ≤ N := Nat.le_of_succ_le (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq ho) hN))
      cases j with
      | zero => exact TT0_nonneg K O o
      | succ j' =>
        apply TT_nonneg_of K O o j'
        cases m with
        | zero =>
          have hlen : o.length = j' := Nat.succ.inj (Nat.succ.inj (ho.trans hl))
          rw [LibNewtonB.esym_big K o (j' + 2) (by rw [hlen]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
          exact congr_le K O (show K.zero = K.mul (esym K o j') K.zero by lib_ring) rfl (LibNewtonK2.sq_nn K O _)
        | succ m' =>
          have hlen : o.length = j' + 1 + m' :=
            Nat.succ.inj (Nat.succ.inj (ho.trans (hl.trans (congrArg Nat.succ (Nat.succ_add (j' + 1) m')))))
          exact lc_of_ni K O h10 j' m' o (newton_aux h10 N o hoN j' m' hlen)
    unfold NI
    exact le_of_diff K O (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) hPS) hc

/-- **Newton's inequalities, every n and k**: for |l| = j + 1 + m (k = j + 1, n − k = m),
    (j+1)(j+2)(m+1)·e_j e_{j+2} ≤ (j+1)²m·e_{j+1}², i.e. (k+1)(n−k+1) e_{k−1}e_{k+1} ≤ k(n−k) e_k². -/
theorem newton_all (h10 : K.one ≠ K.zero) (j m : Nat) (l : List R) (hl : l.length = j + 1 + m) : NI K O j m l :=
  newton_aux K O h10 l.length l (Nat.le_refl _) j m hl

end LibNewtonAll

#print axioms LibNewtonAll.cert
#print axioms LibNewtonAll.lc_of_ni
#print axioms LibNewtonAll.TT0_nonneg
#print axioms LibNewtonAll.newton_aux
#print axioms LibNewtonAll.newton_all

#print axioms LibNewtonAll.TT_nonneg_of
