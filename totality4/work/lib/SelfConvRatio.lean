/-
  lib/SelfConvRatio.lean — T46 shared library (G1356): a ratio inequality for the self-convolution of a log-concave sequence.

  Ordered commutative ring (YMChain.ORing); A with A_k > 0 and A_k A_(k+2) ≤ A_(k+1)², T = A ⋆ A:
    cv_le_scaled    c f_i g_j ≤ d f'_i g'_j for all i + j = n ⇒ c (f ⋆ g)_n ≤ d (f' ⋆ g')_n
    two_sym         2 (D A ⋆ A)_n = n T_n,   D A_k = k A_k     (Leibniz + symmetry)
    self_conv_ratio (n+2) A_(n+2) T_n ≤ (n+1) A_(n+1) T_(n+1)
  (Part (I) of the r = 1 case of agent3 T45 G61: T_n/(n+1) log-concave.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HNewton
import lib.LCConv

namespace LibSelfConvRatio
open DetChain LibRing LibNewton YMChain LibLCConv LibLCSpread LibHNewton LibCvAlg LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cv_le_scaled (c d : R) (g g' : Nat → R) : ∀ (n : Nat) (f f' : Nat → R),
    (∀ i j, i + j = n → O.le (K.mul c (K.mul (f i) (g j))) (K.mul d (K.mul (f' i) (g' j)))) →
    O.le (K.mul c (cv K f g n)) (K.mul d (cv K f' g' n))
  | 0, f, f', h => h 0 0 rfl
  | n + 1, f, f', h => by
    have h0 := h 0 (n + 1) (by lib_nat)
    have ih := cv_le_scaled c d g g' n (fun i => f (i + 1)) (fun i => f' (i + 1))
      (fun i j hij => h (i + 1) j (by rw [← hij]; lib_nat))
    show O.le (K.mul c (K.add (K.mul (f 0) (g (n + 1))) (cv K (fun i => f (i + 1)) g n)))
      (K.mul d (K.add (K.mul (f' 0) (g' (n + 1))) (cv K (fun i => f' (i + 1)) g' n)))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h0 ih)

theorem two_sym (A : Nat → R) (n : Nat) :
    K.add (cv K (Dg K A) A n) (cv K (Dg K A) A n) = K.mul (castN K n) (cv K A A n) := by
  have l := leibniz K n A A
  rw [cv_comm K n A (Dg K A)] at l
  exact l.symm

/-- **Self-convolution ratio inequality.** -/
theorem self_conv_ratio (A : Nat → R)
    (ha : ∀ k, Pos K O (A k)) (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 2)) (A (n + 2))) (cv K A A n))
      (K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K A A (n + 1))) := by
  -- E A_k = (k+1) A_k,  X' A_k = (k+1) A_(k+1)
  have key := cv_le_scaled K O (A (n + 2)) (A (n + 1)) A A n
    (fun k => K.mul (castN K (k + 1)) (A k)) (fun k => K.mul (castN K (k + 1)) (A (k + 1)))
    (fun i j hij => by
      obtain ⟨w, hw⟩ := LibMacMahon.exists_add (show i ≤ n from hij ▸ Nat.le_add_right i j)
      have l := lc_inner K O A ha hla i 1 w
      rw [show i + 1 + 1 + w = n + 2 by rw [hw]; lib_nat, show i + 1 + w = n + 1 by rw [hw]; lib_nat] at l
      have c0 := O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O (i + 1)) (ha j).1
      have m := O.mul_le_mul_right _ _ _ l c0
      exact congr_le K O (by lib_ring) (by lib_ring) m)
  -- 2 cv (E A) A n = (n+2) T_n
  have hE : K.add (cv K (fun k => K.mul (castN K (k + 1)) (A k)) A n) (cv K (fun k => K.mul (castN K (k + 1)) (A k)) A n)
      = K.mul (castN K (n + 2)) (cv K A A n) := by
    have e : ∀ k, K.mul (castN K (k + 1)) (A k) = K.add (Dg K A k) (A k) := fun k => by
      show K.mul (K.add K.one (castN K k)) (A k) = K.add (K.mul (castN K k) (A k)) (A k); lib_ring
    rw [cv_ext K n _ _ A A e (fun _ => rfl), cv_add_l]
    have t := two_sym K A n
    show _ = K.mul (K.add K.one (K.add K.one (castN K n))) (cv K A A n)
    rw [show K.add (K.add (cv K (Dg K A) A n) (cv K A A n)) (K.add (cv K (Dg K A) A n) (cv K A A n))
      = K.add (K.add (cv K (Dg K A) A n) (cv K (Dg K A) A n)) (K.add (cv K A A n) (cv K A A n)) by lib_ring, t]
    lib_ring
  -- 2 cv X' A n = (n+1) T_(n+1)
  have hX : K.add (cv K (fun k => K.mul (castN K (k + 1)) (A (k + 1))) A n) (cv K (fun k => K.mul (castN K (k + 1)) (A (k + 1))) A n)
      = K.mul (castN K (n + 1)) (cv K A A (n + 1)) := by
    have e : cv K (fun k => K.mul (castN K (k + 1)) (A (k + 1))) A n = cv K (Dg K A) A (n + 1) := by
      show _ = K.add (K.mul (K.mul (castN K 0) (A 0)) (A (n + 1))) (cv K (fun i => Dg K A (i + 1)) A n)
      rw [cv_ext K n (fun i => Dg K A (i + 1)) (fun k => K.mul (castN K (k + 1)) (A (k + 1))) A A (fun _ => rfl) (fun _ => rfl)]
      show _ = K.add (K.mul (K.mul K.zero (A 0)) (A (n + 1))) _
      lib_ring
    rw [e]; exact two_sym K A (n + 1)
  have k2 := O.add_le_add _ _ _ _ key key
  have l2 : K.add (K.mul (A (n + 2)) (cv K (fun k => K.mul (castN K (k + 1)) (A k)) A n))
      (K.mul (A (n + 2)) (cv K (fun k => K.mul (castN K (k + 1)) (A k)) A n))
      = K.mul (K.mul (castN K (n + 2)) (A (n + 2))) (cv K A A n) := by
    rw [show K.mul (K.mul (castN K (n + 2)) (A (n + 2))) (cv K A A n) = K.mul (A (n + 2)) (K.mul (castN K (n + 2)) (cv K A A n)) by lib_ring, ← hE]
    lib_ring
  have r2 : K.add (K.mul (A (n + 1)) (cv K (fun k => K.mul (castN K (k + 1)) (A (k + 1))) A n))
      (K.mul (A (n + 1)) (cv K (fun k => K.mul (castN K (k + 1)) (A (k + 1))) A n))
      = K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K A A (n + 1)) := by
    rw [show K.mul (K.mul (castN K (n + 1)) (A (n + 1))) (cv K A A (n + 1)) = K.mul (A (n + 1)) (K.mul (castN K (n + 1)) (cv K A A (n + 1))) by lib_ring, ← hX]
    lib_ring
  exact congr_le K O l2 r2 k2

end LibSelfConvRatio

#print axioms LibSelfConvRatio.cv_le_scaled
#print axioms LibSelfConvRatio.two_sym
#print axioms LibSelfConvRatio.self_conv_ratio
