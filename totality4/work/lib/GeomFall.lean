/-
  lib/GeomFall.lean — T46 shared library (G1980–G1982, for agent3 T45 G56e-4b4c (4): geometric sums with polynomial
  weight, division-free, ordered ring, 0 ≤ ρ ≤ 1).

    Tf ρ d m        Σ_{k<m} C(k,d) ρ^k
    Tf_shift        Tf ρ d (m + d) = ρ^d · Σ_{j<m} C(j+d,d) ρ^j                 (LibGeomPoly.S; any commutative ring)
    geom_fall       (1−ρ)^{d+1} · Σ_{k<m} C(k,d) ρ^k ≤ ρ^d                     (G1980)
    mom1_le         (1−ρ)² · Σ_{k<m} k ρ^k ≤ ρ                                (G1981)
    mom2_le         (1−ρ)³ · Σ_{k<m} k² ρ^k ≤ ρ(1 + ρ)                        (G1981)
    geo0_le         (1−ρ) · Σ_{k<m} ρ^k ≤ 1
    quad_le         A₀, A₁, A₂ ≥ 0 ⇒ (1−ρ)³ Σ_{k<m} (A₀ + A₁k + A₂k²) ρ^k ≤ A₀(1−ρ)² + A₁ρ(1−ρ) + A₂ρ(1+ρ)   (G1982)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomPoly
import lib.ORingBridge
import lib.ChebPow
import lib.BinomRem

namespace LibGeomFall
open DetChain LibRing YMChain LibBinom LibGeomPoly

/-! ## Binomial facts (natural numbers) -/

theorem C_lt : ∀ j d, j < d → C j d = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, d + 1, h => by
    have h1 : j < d := Nat.lt_of_succ_lt_succ h
    show C j d + C j (d + 1) = 0
    rw [C_lt j d h1, C_lt j (d + 1) (Nat.lt_succ_of_lt h1)]

theorem two_C2 : ∀ k, 2 * C k 2 + k = k * k
  | 0 => rfl
  | k + 1 => by
    have ih := two_C2 k
    have e : C (k + 1) 2 = C k 1 + C k 2 := rfl
    rw [e, LibBinomRem.C_one k]
    have : 2 * (k + C k 2) + (k + 1) = (2 * C k 2 + k) + 2 * k + 1 := by lib_nat
    rw [this, ih]; lib_nat

section Ring
variable {R : Type} (K : CRing R)

def Tf (r : R) (d : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (Tf r d m) (K.mul (castN K (C m d)) (pw K r m))

theorem Tf_low (r : R) (d : Nat) : ∀ k, k ≤ d → Tf K r d k = K.zero
  | 0, _ => rfl
  | k + 1, h => by
    show K.add (Tf K r d k) (K.mul (castN K (C k d)) (pw K r k)) = K.zero
    rw [Tf_low r d k (Nat.le_of_succ_le h), C_lt k d h]
    show K.add K.zero (K.mul K.zero (pw K r k)) = K.zero
    lib_ring

theorem Tf_shift (r : R) (d : Nat) : ∀ m, Tf K r d (m + d) = K.mul (pw K r d) (S K r d m)
  | 0 => by
    rw [Nat.zero_add, Tf_low K r d d (Nat.le_refl d)]
    show K.zero = K.mul (pw K r d) K.zero
    lib_ring
  | m + 1 => by
    rw [show m + 1 + d = (m + d) + 1 by lib_nat]
    show K.add (Tf K r d (m + d)) (K.mul (castN K (C (m + d) d)) (pw K r (m + d)))
      = K.mul (pw K r d) (K.add (S K r d m) (K.mul (castN K (C (m + d) d)) (pw K r m)))
    rw [Tf_shift r d m, LibChebPow.pw_add K r m d]
    lib_ring

/-- Σ_{k<m} k ρ^k, Σ_{k<m} k² ρ^k, Σ_{k<m} ρ^k. -/
def M0 (r : R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (M0 r m) (pw K r m)

def M1 (r : R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (M1 r m) (K.mul (castN K m) (pw K r m))

def M2 (r : R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (M2 r m) (K.mul (K.mul (castN K m) (castN K m)) (pw K r m))

/-- Σ_{k<m} (A₀ + A₁k + A₂k²) ρ^k. -/
def MQ (a0 a1 a2 r : R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (MQ a0 a1 a2 r m)
      (K.mul (K.add (K.add a0 (K.mul a1 (castN K m))) (K.mul a2 (K.mul (castN K m) (castN K m)))) (pw K r m))

theorem M0_eq (r : R) : ∀ m, M0 K r m = Tf K r 0 m
  | 0 => rfl
  | m + 1 => by
    show K.add (M0 K r m) (pw K r m) = K.add (Tf K r 0 m) (K.mul (castN K (C m 0)) (pw K r m))
    rw [M0_eq r m, C_zero_right m]
    show _ = K.add _ (K.mul (K.add K.one K.zero) _)
    lib_ring

theorem M1_eq (r : R) : ∀ m, M1 K r m = Tf K r 1 m
  | 0 => rfl
  | m + 1 => by
    show K.add (M1 K r m) (K.mul (castN K m) (pw K r m)) = K.add (Tf K r 1 m) (K.mul (castN K (C m 1)) (pw K r m))
    rw [M1_eq r m, LibBinomRem.C_one m]

theorem castN_mul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [castN_add K (a * b) a, castN_mul a b]
    lib_ring

theorem M2_eq (r : R) : ∀ m, M2 K r m = K.add (K.add (Tf K r 2 m) (Tf K r 2 m)) (Tf K r 1 m)
  | 0 => by show K.zero = K.add (K.add K.zero K.zero) K.zero; lib_ring
  | m + 1 => by
    show K.add (M2 K r m) (K.mul (K.mul (castN K m) (castN K m)) (pw K r m))
      = K.add (K.add (K.add (Tf K r 2 m) (K.mul (castN K (C m 2)) (pw K r m)))
          (K.add (Tf K r 2 m) (K.mul (castN K (C m 2)) (pw K r m))))
          (K.add (Tf K r 1 m) (K.mul (castN K (C m 1)) (pw K r m)))
    have e : K.mul (castN K m) (castN K m) = K.add (K.add (castN K (C m 2)) (castN K (C m 2))) (castN K (C m 1)) := by
      rw [← castN_mul K m m, ← two_C2 m, LibBinomRem.C_one m, castN_add K (2 * C m 2) m,
        show 2 * C m 2 = C m 2 + C m 2 by lib_nat, castN_add K (C m 2) (C m 2)]
    rw [M2_eq r m, e]
    lib_ring

theorem MQ_eq (a0 a1 a2 r : R) : ∀ m,
    MQ K a0 a1 a2 r m = K.add (K.add (K.mul a0 (M0 K r m)) (K.mul a1 (M1 K r m))) (K.mul a2 (M2 K r m))
  | 0 => by show K.zero = K.add (K.add (K.mul a0 K.zero) (K.mul a1 K.zero)) (K.mul a2 K.zero); lib_ring
  | m + 1 => by
    show K.add (MQ K a0 a1 a2 r m) _ = K.add (K.add (K.mul a0 (K.add (M0 K r m) (pw K r m)))
      (K.mul a1 (K.add (M1 K r m) (K.mul (castN K m) (pw K r m)))))
      (K.mul a2 (K.add (M2 K r m) (K.mul (K.mul (castN K m) (castN K m)) (pw K r m))))
    rw [MQ_eq a0 a1 a2 r m]
    lib_ring

end Ring

section Ord
variable {R : Type} (K : CRing R) (O : ORing K)

theorem Tf_nn (r : R) (hr : O.le K.zero r) (d : Nat) : ∀ m, O.le K.zero (Tf K r d m)
  | 0 => O.le_refl _
  | m + 1 => LibBinomTruncK.add_nn K O _ _ (Tf_nn r hr d m)
      (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibChebPow.pw_nonneg K O r hr m))

theorem Tf_mono (r : R) (hr : O.le K.zero r) (d m : Nat) : ∀ j, O.le (Tf K r d m) (Tf K r d (m + j))
  | 0 => O.le_refl _
  | j + 1 => O.le_trans _ _ _ (Tf_mono r hr d m j)
      (LibBinomRem.le_add_nn K O _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibChebPow.pw_nonneg K O r hr _)))

/-- **G1980.** 0 ≤ ρ ≤ 1 ⇒ (1−ρ)^{d+1} Σ_{k<m} C(k,d) ρ^k ≤ ρ^d. -/
theorem geom_fall (r : R) (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r)) (d m : Nat) :
    O.le (K.mul (pw K (sub K K.one r) (d + 1)) (Tf K r d m)) (pw K r d) := by
  have hq := LibChebPow.pw_nonneg K O _ h1r (d + 1)
  have hrd := LibChebPow.pw_nonneg K O r hr d
  have a : O.le (K.mul (Tf K r d m) (pw K (sub K K.one r) (d + 1))) (K.mul (Tf K r d (m + d)) (pw K (sub K K.one r) (d + 1))) :=
    O.mul_le_mul_right _ _ _ (Tf_mono K O r hr d m d) hq
  have g := LibORB.toO K O (geom_poly K (LibORB.posOf K O) r hr h1r d m)
  have b := O.mul_le_mul_right _ _ _ g hrd
  have e1 : K.mul (Tf K r d (m + d)) (pw K (sub K K.one r) (d + 1))
      = K.mul (K.mul (pw K (sub K K.one r) (d + 1)) (S K r d m)) (pw K r d) := by
    rw [Tf_shift K r d m]; lib_ring
  have e2 : K.mul K.one (pw K r d) = pw K r d := by lib_ring
  rw [e1] at a; rw [e2] at b
  have c := O.le_trans _ _ _ a b
  have e3 : K.mul (Tf K r d m) (pw K (sub K K.one r) (d + 1)) = K.mul (pw K (sub K K.one r) (d + 1)) (Tf K r d m) :=
    K.mul_comm _ _
  rw [e3] at c; exact c

theorem pw_one' (x : R) : pw K x 1 = x := by show K.mul K.one x = x; lib_ring
theorem pw_two' (x : R) : pw K x 2 = K.mul x x := by show K.mul (K.mul K.one x) x = _; lib_ring
theorem pw_three' (x : R) : pw K x 3 = K.mul x (K.mul x x) := by show K.mul (K.mul (K.mul K.one x) x) x = _; lib_ring

/-- (1−ρ) Σ_{k<m} ρ^k ≤ 1. -/
theorem geo0_le (r : R) (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r)) (m : Nat) :
    O.le (K.mul (sub K K.one r) (M0 K r m)) K.one := by
  have h := geom_fall K O r hr h1r 0 m
  rw [← M0_eq K r m, pw_one' K] at h
  exact h

/-- **G1981 (first moment).** (1−ρ)² Σ_{k<m} k ρ^k ≤ ρ. -/
theorem mom1_le (r : R) (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r)) (m : Nat) :
    O.le (K.mul (K.mul (sub K K.one r) (sub K K.one r)) (M1 K r m)) r := by
  have h := geom_fall K O r hr h1r 1 m
  rw [← M1_eq K r m, pw_two' K, pw_one' K] at h
  exact h

/-- **G1981 (second moment).** (1−ρ)³ Σ_{k<m} k² ρ^k ≤ ρ(1 + ρ). -/
theorem mom2_le (r : R) (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r)) (m : Nat) :
    O.le (K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (M2 K r m)) (K.mul r (K.add K.one r)) := by
  have h2 := geom_fall K O r hr h1r 2 m
  have h1 := O.mul_le_mul_right _ _ _ (geom_fall K O r hr h1r 1 m) h1r
  rw [pw_three' K, pw_two' K] at h2
  rw [pw_two' K, pw_one' K] at h1
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h2 h2) h1
  have e1 : K.add (K.add (K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (Tf K r 2 m))
      (K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (Tf K r 2 m)))
      (K.mul (K.mul (K.mul (sub K K.one r) (sub K K.one r)) (Tf K r 1 m)) (sub K K.one r))
      = K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (M2 K r m) := by
    rw [M2_eq K r m]; lib_ring
  have e2 : K.add (K.add (K.mul r r) (K.mul r r)) (K.mul r (sub K K.one r)) = K.mul r (K.add K.one r) := by
    unfold sub; lib_ring
  rw [e1, e2] at s; exact s

/-- **G1982.** A₀, A₁, A₂ ≥ 0 ⇒ (1−ρ)³ Σ_{k<m} (A₀ + A₁k + A₂k²) ρ^k ≤ A₀(1−ρ)² + A₁ρ(1−ρ) + A₂ρ(1+ρ). -/
theorem quad_le (a0 a1 a2 r : R) (h0 : O.le K.zero a0) (h1 : O.le K.zero a1) (h2 : O.le K.zero a2)
    (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r)) (m : Nat) :
    O.le (K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (MQ K a0 a1 a2 r m))
      (K.add (K.add (K.mul a0 (K.mul (sub K K.one r) (sub K K.one r))) (K.mul a1 (K.mul r (sub K K.one r))))
        (K.mul a2 (K.mul r (K.add K.one r)))) := by
  have hs2 := O.mul_nonneg _ _ h1r h1r
  have b0 := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ (geo0_le K O r hr h1r m) hs2) h0
  have b1 := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ (mom1_le K O r hr h1r m) h1r) h1
  have b2 := O.mul_le_mul_right _ _ _ (mom2_le K O r hr h1r m) h2
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ b0 b1) b2
  have e1 : K.add (K.add (K.mul (K.mul (K.mul (sub K K.one r) (M0 K r m)) (K.mul (sub K K.one r) (sub K K.one r))) a0)
      (K.mul (K.mul (K.mul (K.mul (sub K K.one r) (sub K K.one r)) (M1 K r m)) (sub K K.one r)) a1))
      (K.mul (K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (M2 K r m)) a2)
      = K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (MQ K a0 a1 a2 r m) := by
    rw [MQ_eq K a0 a1 a2 r m]; lib_ring
  have e2 : K.add (K.add (K.mul (K.mul K.one (K.mul (sub K K.one r) (sub K K.one r))) a0)
      (K.mul (K.mul r (sub K K.one r)) a1)) (K.mul (K.mul r (K.add K.one r)) a2)
      = K.add (K.add (K.mul a0 (K.mul (sub K K.one r) (sub K K.one r))) (K.mul a1 (K.mul r (sub K K.one r))))
        (K.mul a2 (K.mul r (K.add K.one r))) := by lib_ring
  rw [e1, e2] at s; exact s

end Ord

end LibGeomFall

#print axioms LibGeomFall.C_lt
#print axioms LibGeomFall.two_C2
#print axioms LibGeomFall.Tf_low
#print axioms LibGeomFall.Tf_shift
#print axioms LibGeomFall.M2_eq
#print axioms LibGeomFall.MQ_eq
#print axioms LibGeomFall.geom_fall
#print axioms LibGeomFall.geo0_le
#print axioms LibGeomFall.mom1_le
#print axioms LibGeomFall.mom2_le
#print axioms LibGeomFall.quad_le

#print axioms LibGeomFall.M0_eq
#print axioms LibGeomFall.M1_eq
#print axioms LibGeomFall.castN_mul
#print axioms LibGeomFall.Tf_nn
#print axioms LibGeomFall.Tf_mono
#print axioms LibGeomFall.pw_one'
#print axioms LibGeomFall.pw_two'
#print axioms LibGeomFall.pw_three'
