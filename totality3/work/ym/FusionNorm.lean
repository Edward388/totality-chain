/-
  ym/FusionNorm — T45C-CL1-G-b step 2: normalisation of the product weight on an abstract fusion ring.  With the
  trivial representation at index 0 (b₀ = b′₀ = 1, d₀ = 1, N₀₀₀ ≥ 1) the trivial coefficient of the product is
  P₀ ≥ 1, so the bound of ym/FusionCone holds relative to P₀ (the normalised coefficient P_k/(d_k P₀) ≤ C(y) y^{l_k},
  written without division):
      P_k ≤ d_k P₀ C(y) y^{l_k}.
    le_sumR      a nonnegative finite sum is at least each of its terms
    P0_ge        P₀ ≥ 1
    prod_norm    the statement above
  Lean 4 core only, no axioms.
-/
import ym.FusionCone

namespace FusionNorm

open YMChain LinkIntegral ExpProdE FusionCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_sumR (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) : ∀ n k, k < n → O.le (f k) (sumR K f n)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl =>
      have a := le_sumR f hf n k hl
      have b := ExpProdTail.le_add_r K O (sumR K f n) (hf n)
      exact O.le_trans _ _ _ a b
    | inr he =>
      rw [he]
      have b := O.add_le_add _ _ _ _ (ExpProdTail.sumR_nn K O f hf n) (O.le_refl (f n))
      rw [K.zero_add] at b
      exact b

variable {L : Nat} (Φ : Fus K O L)

/-- the product coefficient P_k -/
def P (b b' : Nat → R) (k : Nat) : R :=
  sumR K (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k))) L) L

theorem P0_ge (hL : 0 < L) (b b' : Nat → R) (hb0 : ∀ i, O.le K.zero (b i)) (hb0' : ∀ i, O.le K.zero (b' i))
    (h0 : b 0 = K.one) (h0' : b' 0 = K.one) (hd0 : Φ.d 0 = K.one) (hN : O.le K.one (Φ.N 0 0 0)) :
    O.le K.one (P K O Φ b b' 0) := by
  have tnn : ∀ j i, O.le K.zero (K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j 0))) := fun j i =>
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (hb0 i) (hb0' j)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (Φ.d_nn i) (Φ.d_nn j))
      (Φ.N_nn i j 0))
  have inner := le_sumR K O _ (tnn 0) L 0 hL
  have outer := le_sumR K O (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j))
    (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j 0))) L) (fun j => ExpProdTail.sumR_nn K O _ (tnn j) L) L 0 hL
  have t := O.le_trans _ _ _ inner outer
  rw [h0, h0', hd0] at t
  have e : K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (Φ.N 0 0 0)) = Φ.N 0 0 0 := by lib_ring
  rw [e] at t
  exact O.le_trans _ _ _ hN t

/-- **the product bound relative to the trivial coefficient** -/
theorem prod_norm (h1 : O.le K.zero K.one) (hL : 0 < L) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one)
    (b b' : Nat → R) (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (pwR K y (Φ.lev i + Φ.lev i)))
    (hb0' : ∀ i, O.le K.zero (b' i)) (hb' : ∀ i, O.le (b' i) (pwR K y (Φ.lev i + Φ.lev i)))
    (h0 : b 0 = K.one) (h0' : b' 0 = K.one) (hd0 : Φ.d 0 = K.one) (hN : O.le K.one (Φ.N 0 0 0)) (k : Nat) :
    O.le (P K O Φ b b' k)
      (K.mul (K.mul (K.mul (Φ.d k) (P K O Φ b b' 0)) (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L))
        (pwR K y (Φ.lev k))) := by
  have c := prod_cone K O Φ h1 y hy0 hy1 b b' hb0 hb hb0' hb' k
  have p0 := P0_ge K O Φ hL b b' hb0 hb0' h0 h0' hd0 hN
  have hC : O.le K.zero (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L) :=
    ExpProdTail.sumR_nn K O _ (fun j => O.mul_nonneg _ _ (O.mul_nonneg _ _ (Φ.d_nn j) (Φ.d_nn j))
      (AreaLower.pw_nn K O y hy0 h1 _)) L
  have hX : O.le K.zero (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k)))
      (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (Φ.d_nn k) (AreaLower.pw_nn K O y hy0 h1 _)) hC
  have m := O.mul_le_mul_right _ _ _ p0 hX
  rw [K.one_mul] at m
  have e : K.mul (P K O Φ b b' 0) (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k)))
      (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L)) =
      K.mul (K.mul (K.mul (Φ.d k) (P K O Φ b b' 0)) (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L))
        (pwR K y (Φ.lev k)) := by
    generalize P K O Φ b b' 0 = p
    generalize sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (pwR K y (Φ.lev j))) L = C
    lib_ring
  rw [e] at m
  exact O.le_trans _ _ _ c m

end FusionNorm

#print axioms FusionNorm.le_sumR
#print axioms FusionNorm.P0_ge
#print axioms FusionNorm.prod_norm
