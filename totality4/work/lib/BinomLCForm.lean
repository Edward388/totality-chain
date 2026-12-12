/-
  lib/BinomLCForm.lean — T46 shared library: the "ratio" form of log-concavity relative to C(n+k, k) in binomial-normalized form.

  For k = m+1 ≥ 1 and any T in an ordered ring with 1 ≠ 0:
    (n+2)(n+k+1) T_n T_(n+2) ≤ (n+1)(n+k+2) T_(n+1)²
      ⇔  C(n+k+1,k)² T_n T_(n+2) ≤ C(n+k,k) C(n+k+2,k) T_(n+1)²   (lc_binom ⇒, lc_binom_rev ⇐),
  i.e. T_n / C(n+k, k) is log-concave at n. With k = 2r−1 this turns every G61 weight-r result (SelfConvAll*, G61R2*, G61R3*)
  into the statement "S_n / C(n+2r−1, 2r−1) is log-concave". Uses LibLiggettLink.absorb_up ((n+k+1)C(n+k,k) = (n+1)C(n+k+1,k)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LiggettLink
import lib.NewtonK2
import lib.FallFact

namespace LibBinomLCForm
open DetChain LibRing YMChain LibPascalLC LibBinom

variable {R : Type} (K : CRing R)

theorem lc_binom (O : ORing K) (h10 : K.one ≠ K.zero) (T : Nat → R) (m n : Nat)
    (h : O.le (K.mul (K.mul (castN K (n + 2)) (castN K (m + 1 + n + 1))) (K.mul (T n) (T (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (m + 1 + n + 2))) (K.mul (T (n + 1)) (T (n + 1))))) :
    O.le (K.mul (K.mul (castN K (C (m + 1 + n + 1) (m + 1))) (castN K (C (m + 1 + n + 1) (m + 1)))) (K.mul (T n) (T (n + 2))))
      (K.mul (K.mul (castN K (C (m + 1 + n) (m + 1))) (castN K (C (m + 1 + n + 2) (m + 1)))) (K.mul (T (n + 1)) (T (n + 1)))) := by
  have e1 : K.mul (castN K (m + 1 + n + 1)) (castN K (C (m + 1 + n) (m + 1)))
      = K.mul (castN K (n + 1)) (castN K (C (m + 1 + n + 1) (m + 1))) := LibLiggettLink.absorb_up K m n
  have e2 : K.mul (castN K (m + 1 + n + 2)) (castN K (C (m + 1 + n + 1) (m + 1)))
      = K.mul (castN K (n + 2)) (castN K (C (m + 1 + n + 2) (m + 1))) := LibLiggettLink.absorb_up K m (n + 1)
  have c0 := LibLCHeat.castN_nonneg K O
  have ha := c0 (C (m + 1 + n) (m + 1))
  have hb := c0 (C (m + 1 + n + 1) (m + 1))
  have hx : castN K (n + 2) ≠ K.zero := LibNewtonK2.castN_succ_ne_zero K O h10 (n + 1)
  have hy : castN K (n + 1) ≠ K.zero := LibNewtonK2.castN_succ_ne_zero K O h10 n
  generalize castN K (C (m + 1 + n) (m + 1)) = a at e1 ha ⊢
  generalize castN K (C (m + 1 + n + 1) (m + 1)) = b at e1 e2 hb ⊢
  generalize castN K (C (m + 1 + n + 2) (m + 1)) = c at e2 ⊢
  generalize K.mul (T n) (T (n + 2)) = P at h ⊢
  generalize K.mul (T (n + 1)) (T (n + 1)) = Q at h ⊢
  have m1 := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ ha hb)
  have L : K.mul (K.mul (K.mul (castN K (n + 2)) (castN K (m + 1 + n + 1))) P) (K.mul a b)
      = K.mul (K.mul (K.mul b b) P) (K.mul (castN K (n + 1)) (castN K (n + 2))) :=
    calc _ = K.mul (K.mul (castN K (n + 2)) (K.mul b P)) (K.mul (castN K (m + 1 + n + 1)) a) := by lib_ring
      _ = K.mul (K.mul (castN K (n + 2)) (K.mul b P)) (K.mul (castN K (n + 1)) b) := by rw [e1]
      _ = _ := by lib_ring
  have Rr : K.mul (K.mul (K.mul (castN K (n + 1)) (castN K (m + 1 + n + 2))) Q) (K.mul a b)
      = K.mul (K.mul (K.mul a c) Q) (K.mul (castN K (n + 1)) (castN K (n + 2))) :=
    calc _ = K.mul (K.mul (castN K (n + 1)) (K.mul a Q)) (K.mul (castN K (m + 1 + n + 2)) b) := by lib_ring
      _ = K.mul (K.mul (castN K (n + 1)) (K.mul a Q)) (K.mul (castN K (n + 2)) c) := by rw [e2]
      _ = _ := by lib_ring
  have d := congr_le K O L Rr m1
  have d1 : O.le (K.mul (K.mul (K.mul (K.mul b b) P) (castN K (n + 1))) (castN K (n + 2)))
      (K.mul (K.mul (K.mul (K.mul a c) Q) (castN K (n + 1))) (castN K (n + 2))) :=
    congr_le K O (by lib_ring) (by lib_ring) d
  have d2 := O.pos_cancel _ _ _ (c0 (n + 2)) hx d1
  exact O.pos_cancel _ _ _ (c0 (n + 1)) hy d2

theorem C_add_pos : ∀ k q : Nat, 1 ≤ C (k + q) k
  | 0, q => by rw [Nat.zero_add, C_zero_right]; exact Nat.le_refl 1
  | k + 1, q => by
    rw [Nat.succ_add]
    show 1 ≤ C (k + q) k + C (k + q) (k + 1)
    exact Nat.le_trans (C_add_pos k q) (Nat.le_add_right _ _)

theorem castN_pos_ne (O : ORing K) (h10 : K.one ≠ K.zero) (c : Nat) (h : 1 ≤ c) : castN K c ≠ K.zero :=
  match LibFallFact.le_ex 1 c h with
  | ⟨d, hd⟩ => by rw [hd, Nat.add_comm]; exact LibNewtonK2.castN_succ_ne_zero K O h10 d

/-- converse of lc_binom: the binomially normalized form gives back the ratio form. -/
theorem lc_binom_rev (O : ORing K) (h10 : K.one ≠ K.zero) (T : Nat → R) (m n : Nat)
    (h : O.le (K.mul (K.mul (castN K (C (m + 1 + n + 1) (m + 1))) (castN K (C (m + 1 + n + 1) (m + 1)))) (K.mul (T n) (T (n + 2))))
      (K.mul (K.mul (castN K (C (m + 1 + n) (m + 1))) (castN K (C (m + 1 + n + 2) (m + 1)))) (K.mul (T (n + 1)) (T (n + 1))))) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (m + 1 + n + 1))) (K.mul (T n) (T (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (m + 1 + n + 2))) (K.mul (T (n + 1)) (T (n + 1)))) := by
  have e1 : K.mul (castN K (m + 1 + n + 1)) (castN K (C (m + 1 + n) (m + 1)))
      = K.mul (castN K (n + 1)) (castN K (C (m + 1 + n + 1) (m + 1))) := LibLiggettLink.absorb_up K m n
  have e2 : K.mul (castN K (m + 1 + n + 2)) (castN K (C (m + 1 + n + 1) (m + 1)))
      = K.mul (castN K (n + 2)) (castN K (C (m + 1 + n + 2) (m + 1))) := LibLiggettLink.absorb_up K m (n + 1)
  have c0 := LibLCHeat.castN_nonneg K O
  have ha := c0 (C (m + 1 + n) (m + 1))
  have hb := c0 (C (m + 1 + n + 1) (m + 1))
  have ha0 : castN K (C (m + 1 + n) (m + 1)) ≠ K.zero :=
    castN_pos_ne K O h10 _ (by rw [show m + 1 + n = (m + 1) + n from rfl]; exact C_add_pos (m + 1) n)
  have hb0 : castN K (C (m + 1 + n + 1) (m + 1)) ≠ K.zero :=
    castN_pos_ne K O h10 _ (by rw [show m + 1 + n + 1 = (m + 1) + (n + 1) from rfl]; exact C_add_pos (m + 1) (n + 1))
  have cxy : O.le K.zero (K.mul (castN K (n + 1)) (castN K (n + 2))) := O.mul_nonneg _ _ (c0 _) (c0 _)
  generalize castN K (C (m + 1 + n) (m + 1)) = a at e1 ha ha0 h ⊢
  generalize castN K (C (m + 1 + n + 1) (m + 1)) = b at e1 e2 hb hb0 h ⊢
  generalize castN K (C (m + 1 + n + 2) (m + 1)) = c at e2 h ⊢
  generalize K.mul (T n) (T (n + 2)) = P at h ⊢
  generalize K.mul (T (n + 1)) (T (n + 1)) = Q at h ⊢
  have m1 := O.mul_le_mul_right _ _ _ h cxy
  have L : K.mul (K.mul (K.mul b b) P) (K.mul (castN K (n + 1)) (castN K (n + 2)))
      = K.mul (K.mul (K.mul (K.mul (castN K (n + 2)) (castN K (m + 1 + n + 1))) P) a) b :=
    calc _ = K.mul (K.mul (castN K (n + 2)) (K.mul b P)) (K.mul (castN K (n + 1)) b) := by lib_ring
      _ = K.mul (K.mul (castN K (n + 2)) (K.mul b P)) (K.mul (castN K (m + 1 + n + 1)) a) := by rw [e1]
      _ = _ := by lib_ring
  have Rr : K.mul (K.mul (K.mul a c) Q) (K.mul (castN K (n + 1)) (castN K (n + 2)))
      = K.mul (K.mul (K.mul (K.mul (castN K (n + 1)) (castN K (m + 1 + n + 2))) Q) a) b :=
    calc _ = K.mul (K.mul (castN K (n + 1)) (K.mul a Q)) (K.mul (castN K (n + 2)) c) := by lib_ring
      _ = K.mul (K.mul (castN K (n + 1)) (K.mul a Q)) (K.mul (castN K (m + 1 + n + 2)) b) := by rw [e2]
      _ = _ := by lib_ring
  have d := congr_le K O L Rr m1
  have d2 := O.pos_cancel _ _ _ hb hb0 d
  exact O.pos_cancel _ _ _ ha ha0 d2

end LibBinomLCForm

#print axioms LibBinomLCForm.lc_binom
#print axioms LibBinomLCForm.C_add_pos
#print axioms LibBinomLCForm.castN_pos_ne
#print axioms LibBinomLCForm.lc_binom_rev
