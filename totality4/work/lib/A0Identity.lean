/-
  lib/A0Identity.lean — T46 shared library (G1047d): agent3's G44-A0 identity for sequences of every length.

  X : Nat → R supported on [0, L), N = M + 1 with L ≤ M, X_{−1} := 0, Z_k = X_{k−1} + X_{k+1},
  D(x,y) = X_x Z_y − X_y Z_x, S(i,j) = Σ_{t<N} D(i+t, j+t) (the tail sum S_w(x) with x = i, w = j − i),
    c₀ = Σ X_i²,  c₁ = Σ X_i Z_i,  c₂ = Σ Z_i² − c₀                                  (sums over i < N)
  (for agent3's c_m = Σ_{j,k} X_j X_k cg(j,k,m): c₀, c₁ = 2Σ X_a X_{a+1} and c₂ = Σ_{j≥1} X_j² + 2Σ X_j X_{j+2} are these).
    a0_identity     3 c₁² − 4 c₀ c₂ = 4 Σ_{j<N} Σ_{i<j} (S(i,j)² − D(i,j)²)
    a0_vgood        ordered ring, D(a,b) ≥ 0 for all a < b  ⇒  4 c₀ c₂ ≤ 3 c₁²
  Proof: c₂ = ΣZ² − c₀; Lagrange (A0Lagrange.lagrange_D); S(i,j) = X_iX_{j−1} − X_{i−1}X_j (A0Lagrange.S2_closed);
  Σ_{i≤j}(X_iX_j − X_{i−1}X_{j+1})² = c₀² − Y² (A0Square); c₁ = 2Y.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.A0Lagrange
import lib.SqMono
import lib.PascalLC

namespace LibA0Identity
open DetChain LibRing YMChain LibA0Telescope LibA0Square LibA0Lagrange

variable {R : Type} (K : CRing R)

theorem ssum_neg (f : Nat → R) : ∀ N, ssum K (fun t => K.neg (f t)) N = K.neg (ssum K f N)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | N + 1 => by
    show K.add (ssum K (fun t => K.neg (f t)) N) (K.neg (f N)) = K.neg (K.add (ssum K f N) (f N))
    rw [ssum_neg f N]; lib_ring

variable (X : Nat → R)

def Ssq (N : Nat) : R :=
  ssum K (fun j => ssum K (fun i => K.add (K.mul (S2 K X i j N) (S2 K X i j N)) (K.neg (K.mul (D K X i j) (D K X i j)))) j) N

/-- **agent3's G44-A0 identity, every length.** -/
theorem a0_identity (L : Nat) (hX : ∀ k, L ≤ k → X k = K.zero) (M : Nat) (hM : L ≤ M) :
    K.add (K.mul (castN K 3) (K.mul (ssum K (fun i => K.mul (X i) (Z K X i)) (M + 1)) (ssum K (fun i => K.mul (X i) (Z K X i)) (M + 1))))
        (K.neg (K.mul (castN K 4) (K.mul (ssum K (fun i => K.mul (X i) (X i)) (M + 1))
          (sub K (ssum K (fun i => K.mul (Z K X i) (Z K X i)) (M + 1)) (ssum K (fun i => K.mul (X i) (X i)) (M + 1))))))
      = K.mul (castN K 4) (Ssq K X (M + 1)) := by
  have hN : L + 1 ≤ M + 1 := Nat.succ_le_succ hM
  -- split the double sum
  have split : Ssq K X (M + 1)
      = K.add (ssum K (fun j => ssum K (fun i => K.mul (S2 K X i j (M + 1)) (S2 K X i j (M + 1))) j) (M + 1))
          (K.neg (ssum K (fun j => ssum K (fun i => K.mul (D K X i j) (D K X i j)) j) (M + 1))) := by
    unfold Ssq
    rw [ssum_ext K _ (fun j => K.add (ssum K (fun i => K.mul (S2 K X i j (M + 1)) (S2 K X i j (M + 1))) j)
        (K.neg (ssum K (fun i => K.mul (D K X i j) (D K X i j)) j))) (fun j => by rw [ssum_add, ssum_neg]) (M + 1)]
    rw [ssum_add, ssum_neg]
  -- the S part is A0Square's F
  have hS : ssum K (fun j => ssum K (fun i => K.mul (S2 K X i j (M + 1)) (S2 K X i j (M + 1))) j) (M + 1) = F K X M := by
    rw [ssum_ext K _ (fun j => ssum K (fun i => K.mul (sub K (K.mul (X i) (Xm K X j)) (K.mul (Xm K X i) (X j)))
        (sub K (K.mul (X i) (Xm K X j)) (K.mul (Xm K X i) (X j)))) j)
        (fun j => ssum_ext K _ _ (fun i => by rw [S2_closed K X L hX i j (M + 1) hN]) j) (M + 1)]
    rw [ssum_succ_left]
    show K.add K.zero (F K X M) = F K X M
    lib_ring
  rw [split, hS, msq_sum_supp K X L hX M hM, ← lagrange_D, xz_eq K X L hX M hM]
  show K.add (K.mul (castN K 3) (K.mul (K.add (Y K X M) (Y K X M)) (K.add (Y K X M) (Y K X M))))
      (K.neg (K.mul (castN K 4) (K.mul (K.add (c0 K X M) (K.mul (X M) (X M)))
        (sub K (ssum K (fun i => K.mul (Z K X i) (Z K X i)) (M + 1)) (K.add (c0 K X M) (K.mul (X M) (X M)))))))
    = K.mul (castN K 4) (K.add (K.add (K.mul (c0 K X M) (c0 K X M)) (K.neg (K.mul (Y K X M) (Y K X M))))
        (K.neg (K.add (K.mul (K.add (c0 K X M) (K.mul (X M) (X M))) (ssum K (fun i => K.mul (Z K X i) (Z K X i)) (M + 1)))
          (K.neg (K.mul (K.add (Y K X M) (Y K X M)) (K.add (Y K X M) (Y K X M)))))))
  rw [hX M hM]
  lib_ring

variable (O : ORing K)

theorem nn_add0 {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  LibPascalLC.congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem ssum_nonneg_lt (f : Nat → R) : ∀ N, (∀ t, t < N → O.le K.zero (f t)) → O.le K.zero (ssum K f N)
  | 0, _ => O.le_refl _
  | N + 1, h => nn_add0 K O (ssum_nonneg_lt f N (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h N (Nat.lt_succ_self N))

theorem S2_ge_D (M i j : Nat) (hij : i < j) (hD : ∀ a b, a < b → O.le K.zero (D K X a b)) :
    O.le (D K X i j) (S2 K X i j (M + 1)) := by
  unfold S2
  rw [ssum_succ_left]
  have tail : O.le K.zero (ssum K (fun t => D K X (i + (t + 1)) (j + (t + 1))) M) :=
    ssum_nonneg_lt K O _ M (fun t _ => hD _ _ (Nat.add_lt_add_right hij (t + 1)))
  exact LibPascalLC.congr_le K O (show K.add (D K X i j) K.zero = D K X i j by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (D K X i j)) tail)

/-- **v-good sequences satisfy the n = 0 inequality**: D(a,b) ≥ 0 for a < b ⇒ 4c₀c₂ ≤ 3c₁². -/
theorem a0_vgood (L : Nat) (hX : ∀ k, L ≤ k → X k = K.zero) (M : Nat) (hM : L ≤ M)
    (hD : ∀ a b, a < b → O.le K.zero (D K X a b)) :
    O.le (K.mul (castN K 4) (K.mul (ssum K (fun i => K.mul (X i) (X i)) (M + 1))
          (sub K (ssum K (fun i => K.mul (Z K X i) (Z K X i)) (M + 1)) (ssum K (fun i => K.mul (X i) (X i)) (M + 1)))))
      (K.mul (castN K 3) (K.mul (ssum K (fun i => K.mul (X i) (Z K X i)) (M + 1)) (ssum K (fun i => K.mul (X i) (Z K X i)) (M + 1)))) := by
  have hpos : O.le K.zero (Ssq K X (M + 1)) := by
    unfold Ssq
    refine ssum_nonneg_lt K O _ (M + 1) (fun j _ => ssum_nonneg_lt K O _ j (fun i hi => ?_))
    have h1 := LibSqMono.sq_le_sq_O K O (hD i j hi) (S2_ge_D K X O M i j hi hD)
    exact LibPascalLC.congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg (K.mul (D K X i j) (D K X i j)))))
  have e := a0_identity K X L hX M hM
  have h4 := O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O 4) hpos
  rw [← e] at h4
  exact LibPascalLC.congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h4 (O.le_refl (K.mul (castN K 4) (K.mul (ssum K (fun i => K.mul (X i) (X i)) (M + 1))
      (sub K (ssum K (fun i => K.mul (Z K X i) (Z K X i)) (M + 1)) (ssum K (fun i => K.mul (X i) (X i)) (M + 1)))))))

end LibA0Identity

#print axioms LibA0Identity.a0_identity
#print axioms LibA0Identity.a0_vgood

#print axioms LibA0Identity.ssum_neg
#print axioms LibA0Identity.nn_add0
#print axioms LibA0Identity.ssum_nonneg_lt
#print axioms LibA0Identity.S2_ge_D
