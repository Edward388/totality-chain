/-
  lib/SelfConvRatio2.lean — T46 shared library (G1366): the ratio inequality for S = X ⋆ X, X_k = (k+1) A_k.

  Ordered commutative ring (YMChain.ORing); A with A_k > 0 and A_k A_(k+2) ≤ A_(k+1)²:
    self_conv_ratio2   (n+4) A_(n+2) S_n ≤ (n+1) A_(n+1) S_(n+1)
  equivalently C(n+4,3) A_(n+2) S_n ≤ C(n+3,3) A_(n+1) S_(n+1): the boundary part of agent3 T45 G61 (r = 2).
  Proof: (n+4) S_n = 2((k+2) X_k ⋆ X)_n and (n+1) S_(n+1) = 2((k+1) X_(k+1) ⋆ X)_n (Leibniz + symmetry), then termwise
  (i+2)(i+1) A_i A_(n+2) ≤ (i+1)(i+2) A_(i+1) A_(n+1).  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvRatio

namespace LibSelfConvRatio2
open DetChain LibRing LibNewton YMChain LibLCConv LibLCSpread LibHNewton LibCvAlg LibPascalLC LibSelfConvRatio

variable {R : Type} (K : CRing R) (O : ORing K)

theorem self_conv_ratio2 (A : Nat → R)
    (ha : ∀ k, Pos K O (A k)) (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 4)) (A (n + 2))) (cv K (fun k => K.mul (castN K (k + 1)) (A k)) (fun k => K.mul (castN K (k + 1)) (A k)) n))
      (K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K (fun k => K.mul (castN K (k + 1)) (A k)) (fun k => K.mul (castN K (k + 1)) (A k)) (n + 1))) := by
  let X : Nat → R := fun k => K.mul (castN K (k + 1)) (A k)
  show O.le (K.mul (K.mul (castN K (n + 4)) (A (n + 2))) (cv K X X n)) (K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K X X (n + 1)))
  have key := cv_le_scaled K O (A (n + 2)) (A (n + 1)) X X n
    (fun k => K.mul (castN K (k + 2)) (X k)) (fun k => K.mul (castN K (k + 1)) (X (k + 1)))
    (fun i j hij => by
      obtain ⟨w, hw⟩ := LibMacMahon.exists_add (show i ≤ n from hij ▸ Nat.le_add_right i j)
      have l := lc_inner K O A ha hla i 1 w
      rw [show i + 1 + 1 + w = n + 2 by rw [hw]; lib_nat, show i + 1 + w = n + 1 by rw [hw]; lib_nat] at l
      have c0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O (i + 2)) (LibLCHeat.castN_nonneg K O (i + 1)))
        (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O (j + 1)) (ha j).1)
      have m := O.mul_le_mul_right _ _ _ l c0
      show O.le (K.mul (A (n + 2)) (K.mul (K.mul (castN K (i + 2)) (K.mul (castN K (i + 1)) (A i))) (K.mul (castN K (j + 1)) (A j))))
        (K.mul (A (n + 1)) (K.mul (K.mul (castN K (i + 1)) (K.mul (castN K (i + 1 + 1)) (A (i + 1)))) (K.mul (castN K (j + 1)) (A j))))
      rw [show i + 1 + 1 = i + 2 by lib_nat]
      exact congr_le K O (by lib_ring) (by lib_ring) m)
  have hE : K.add (cv K (fun k => K.mul (castN K (k + 2)) (X k)) X n) (cv K (fun k => K.mul (castN K (k + 2)) (X k)) X n)
      = K.mul (castN K (n + 4)) (cv K X X n) := by
    have e : ∀ k, K.mul (castN K (k + 2)) (X k) = K.add (Dg K X k) (K.add (X k) (X k)) := fun k => by
      show K.mul (K.add K.one (K.add K.one (castN K k))) (X k) = K.add (K.mul (castN K k) (X k)) (K.add (X k) (X k)); lib_ring
    rw [cv_ext K n _ _ X X e (fun _ => rfl), cv_add_l, cv_add_l]
    have t := two_sym K X n
    show _ = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (castN K n))))) (cv K X X n)
    rw [show K.add (K.add (cv K (Dg K X) X n) (K.add (cv K X X n) (cv K X X n))) (K.add (cv K (Dg K X) X n) (K.add (cv K X X n) (cv K X X n)))
      = K.add (K.add (cv K (Dg K X) X n) (cv K (Dg K X) X n)) (K.add (K.add (cv K X X n) (cv K X X n)) (K.add (cv K X X n) (cv K X X n))) by lib_ring, t]
    lib_ring
  have hX : K.add (cv K (fun k => K.mul (castN K (k + 1)) (X (k + 1))) X n) (cv K (fun k => K.mul (castN K (k + 1)) (X (k + 1))) X n)
      = K.mul (castN K (n + 1)) (cv K X X (n + 1)) := by
    have e : cv K (fun k => K.mul (castN K (k + 1)) (X (k + 1))) X n = cv K (Dg K X) X (n + 1) := by
      show _ = K.add (K.mul (K.mul (castN K 0) (X 0)) (X (n + 1))) (cv K (fun i => Dg K X (i + 1)) X n)
      rw [cv_ext K n (fun i => Dg K X (i + 1)) (fun k => K.mul (castN K (k + 1)) (X (k + 1))) X X (fun _ => rfl) (fun _ => rfl)]
      show _ = K.add (K.mul (K.mul K.zero (X 0)) (X (n + 1))) _
      lib_ring
    rw [e]; exact two_sym K X (n + 1)
  have k2 := O.add_le_add _ _ _ _ key key
  have l2 : K.add (K.mul (A (n + 2)) (cv K (fun k => K.mul (castN K (k + 2)) (X k)) X n))
      (K.mul (A (n + 2)) (cv K (fun k => K.mul (castN K (k + 2)) (X k)) X n))
      = K.mul (K.mul (castN K (n + 4)) (A (n + 2))) (cv K X X n) := by
    rw [show K.mul (K.mul (castN K (n + 4)) (A (n + 2))) (cv K X X n) = K.mul (A (n + 2)) (K.mul (castN K (n + 4)) (cv K X X n)) by lib_ring, ← hE]
    lib_ring
  have r2 : K.add (K.mul (A (n + 1)) (cv K (fun k => K.mul (castN K (k + 1)) (X (k + 1))) X n))
      (K.mul (A (n + 1)) (cv K (fun k => K.mul (castN K (k + 1)) (X (k + 1))) X n))
      = K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K X X (n + 1)) := by
    rw [show K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K X X (n + 1)) = K.mul (A (n + 1)) (K.mul (castN K (n + 1)) (cv K X X (n + 1))) by lib_ring, ← hX]
    lib_ring
  exact congr_le K O l2 r2 k2

end LibSelfConvRatio2

#print axioms LibSelfConvRatio2.self_conv_ratio2
