/-
  lib/acc/AccMixedClosedB.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m, closed form): the
  arithmetic of the mixed-prime size bounds. With layer primes at most K, e + 1 = depth (4B), t = 3 depth (2 G S),
  S ≤ 3B slots, G ≤ 2g layers, #ss ≤ (((K+1)^(e+1))^2)^t)^G and the fold bounds Dn, depth Nn ≤ (4X(2 depth #ss + 4))^(3^G)
  (AccMixedSize.dn_cubeN with X of AccMixedBX), both the fan-in Dn and the depth of sqNat (K+1) (depth2 Nn) · (#ss · Nn)
  are at most A^Km with A = cC K E g · depth B and Km = 15 · 9^g + 6 (mixed_bound).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedBX

namespace LibAccMixedClosedB
open LibAccClosedArith LibAccClosedField LibAccClosedBound LibAccFqLayer LibAccB3Cube LibAccUnionL LibAccAmpDepth
  LibAccEvalI LibAccPrimeList LibAccLayerDeg LibAccGateDeg LibAccShortBits LibAccDepth2

/-- the exponent Km. -/
def kKm (g : Nat) : Nat := 15 * 9 ^ g + 6

/-- **The mixed-prime closed-form bounds.** -/
theorem mixed_bound (K E g B S G e Ss Dn Nn : Nat) (hB : 1 ≤ B) (hS : S ≤ 3 * B) (hG : G ≤ 2 * g)
    (he : e + 1 = depth (4 * B))
    (hSs : Ss ≤ (((K + 1) ^ (e + 1) * (K + 1) ^ (e + 1)) ^ (3 * depth (2 * G * S))) ^ G)
    (hDn : Dn ≤ (4 * (Eb K (3 * depth (2 * G * S)) E * (depth 5 + depth (8 * B * (K + 1)) + 1)) *
      (2 * depth Ss + 4)) ^ (3 ^ G))
    (hNn : depth Nn ≤ (4 * (Eb K (3 * depth (2 * G * S)) E * (depth 5 + depth (8 * B * (K + 1)) + 1)) *
      (2 * depth Ss + 4)) ^ (3 ^ G)) :
    Dn ≤ (cC K E g * depth B) ^ kKm g ∧
    depth (sqNat (K + 1) (depth2 Nn) * (Ss * Nn)) ≤ (cC K E g * depth B) ^ kKm g := by
  obtain ⟨b2, b24, bk1, bd, bdE, b4B, b12, b8⟩ := base_le K E g B hB
  have hd8 : depth (8 * B * (K + 1)) ≤ depth (8 * (K + 1)) + depth B :=
    Nat.le_trans (Nat.le_of_eq (congrArg depth (by lib_nat : 8 * B * (K + 1) = 8 * (K + 1) * B))) (depth_mul _ _)
  have hGS : depth (2 * G * S) ≤ depth (12 * (g + 1)) + depth B := by
    have h1 : 2 * G * S ≤ 12 * (g + 1) * B :=
      Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hG) hS)
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : 2 * (2 * g) * (3 * B) = 12 * g * B))
          (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 12 (Nat.le_succ g))))
    exact Nat.le_trans (depth_mono h1) (depth_mul _ _)
  have hN := pow_le_two (K + 1) (depth (K + 1)) (e + 1) (le_pow_depth (K + 1))
  have h3G : 3 ^ G ≤ 9 ^ g :=
    Nat.le_trans (pw_le_r (by decide : 1 ≤ 3) hG) (Nat.le_of_eq (pow_mul' 3 2 g).symm)
  have hd5 : depth 5 ≤ 3 := depth_min (by decide : 5 < 2 ^ 3)
  have hd2 : depth 2 ≤ 2 := depth_min (by decide : 2 < 2 ^ 2)
  have hdp : depth (K + 1) ≤ K + 1 := depth_self _
  have hEb := eb_le K (3 * depth (2 * G * S)) E
  have hsq := depth_sq (K + 1) (depth2 Nn)
  have h2j : 2 ^ depth2 Nn ≤ 2 * depth (2 * Nn) + 1 := depth_le _
  have h2N : depth (2 * Nn) ≤ 2 + depth Nn := Nat.le_trans (depth_mul 2 Nn) (Nat.add_le_add_right hd2 _)
  have hm3 : depth (sqNat (K + 1) (depth2 Nn) * (Ss * Nn)) ≤ depth (sqNat (K + 1) (depth2 Nn)) + (depth Ss + depth Nn) :=
    Nat.le_trans (depth_mul _ _) (Nat.add_le_add_left (depth_mul _ _) _)
  generalize cC K E g * depth B = A at b2 b24 bk1 bd bdE b4B b12 b8 ⊢
  rw [← he] at b4B
  generalize depth (sqNat (K + 1) (depth2 Nn) * (Ss * Nn)) = dTot at hm3 ⊢
  generalize depth (sqNat (K + 1) (depth2 Nn)) = dsq at hsq hm3
  generalize 2 ^ depth2 Nn = tj at hsq h2j
  generalize depth (2 * Nn) = d2N at h2j h2N
  generalize depth Nn = dN at hNn h2N hm3
  generalize depth (8 * (K + 1)) + depth B = x8 at hd8 b8
  generalize depth (12 * (g + 1)) + depth B = x12 at hGS b12
  generalize depth (2 * G * S) = m at hGS hEb hSs hDn hNn
  generalize depth (8 * B * (K + 1)) = d8 at hd8 hDn hNn
  generalize depth (K + 1) = dp at hN hdp hsq
  generalize (K + 1) ^ (e + 1) = N at hN hSs
  generalize Eb K (3 * m) E = eb at hEb hDn hNn
  generalize depth 5 = d5 at hd5 hDn hNn
  generalize dE K E = c at bdE hEb
  have hA1 : 1 ≤ A := Nat.le_trans (Nat.le_succ 1) b2
  have aA : ∀ x, x ≤ A → x ≤ A ^ 1 := fun x h => aOne h
  have Ak : K ≤ A ^ 1 := aA _ (Nat.le_trans (Nat.le_succ K) bk1)
  have Ap : dp ≤ A ^ 1 := aA _ (Nat.le_trans hdp bk1)
  have Af : e + 1 ≤ A ^ 1 := aA _ b4B
  have At : 3 * m ≤ A ^ 1 := aA _ (Nat.le_trans (Nat.mul_le_mul_left 3 hGS) b12)
  have AG : G ≤ A ^ 1 := aA _ (Nat.le_trans (Nat.le_trans hG (Nat.le_refl _)) bd)
  have Ac : c ≤ A ^ 1 := aA _ bdE
  have A2 : 2 ≤ A ^ 1 := aA _ b2
  have A1 : 1 ≤ A ^ 1 := aA _ hA1
  have A4 : 4 ≤ A ^ 1 := aA _ (Nat.le_trans (by decide : 4 ≤ 24) b24)
  have A5 : d5 ≤ A ^ 1 := aA _ (Nat.le_trans hd5 (Nat.le_trans (by decide : 3 ≤ 24) b24))
  have A8 : d8 ≤ A ^ 1 := aA _ (Nat.le_trans hd8 b8)
  have one_le : ∀ i, 1 ≤ A ^ i := one_le_pow hA1
  have Eeb : eb ≤ A ^ (1 + 1 + 1) := Nat.le_trans hEb (aAdd b2 (aMul At Ak) (aAdd b2 Ac A1))
  have EY : d5 + d8 + 1 ≤ A ^ (1 + 1 + 1) := aAdd b2 (aAdd b2 A5 A8) (one_le _)
  have EX : 4 * (eb * (d5 + d8 + 1)) ≤ A ^ (1 + (3 + 3)) := aMul A4 (aMul Eeb EY)
  -- seeds
  have hNN : N * N ≤ 2 ^ (dp * (e + 1) + dp * (e + 1)) := by rw [pow_add']; exact Nat.mul_le_mul hN hN
  have hSd : Ss ≤ 2 ^ ((dp * (e + 1) + dp * (e + 1)) * (3 * m) * G) :=
    Nat.le_trans hSs (pow_le_two _ _ G (pow_le_two _ _ _ hNN))
  have EZ : (dp * (e + 1) + dp * (e + 1)) * (3 * m) * G ≤ A ^ (1 + 1 + 1 + 1 + 1) :=
    aMul (aMul (aAdd b2 (aMul Ap Af) (aMul Ap Af)) At) AG
  generalize (dp * (e + 1) + dp * (e + 1)) * (3 * m) * G = Z at hSd EZ
  have EDS : depth Ss ≤ A ^ (5 + 1) := Nat.le_trans (depth_min (LibAccClosedBound.lt_pow_succ hSd)) (aAdd b2 EZ (one_le _))
  generalize depth Ss = dS at EDS hDn hNn hm3
  have Eb2 : 2 * dS + 4 ≤ A ^ (1 + 6 + 1) := aAdd b2 (aMul A2 EDS) (aMono hA1 A4 (by decide))
  have Ebase : 4 * (eb * (d5 + d8 + 1)) * (2 * dS + 4) ≤ A ^ (1 + (3 + 3) + (1 + 6 + 1)) := aMul EX Eb2
  have EV : (4 * (eb * (d5 + d8 + 1)) * (2 * dS + 4)) ^ (3 ^ G) ≤ A ^ (15 * 9 ^ g) :=
    aMono hA1 (aPow Ebase (3 ^ G)) (Nat.mul_le_mul_left 15 h3G)
  generalize (4 * (eb * (d5 + d8 + 1)) * (2 * dS + 4)) ^ (3 ^ G) = V at EV hDn hNn
  have hW6 : 6 ≤ 15 * 9 ^ g := Nat.le_trans (by decide : 6 ≤ 15 * 1)
    (Nat.mul_le_mul_left 15 (LibAccClosedArith.one_le_pow (by decide : 1 ≤ 9) g))
  refine ⟨aMono hA1 (Nat.le_trans hDn EV) (Nat.le_add_right _ 6), ?_⟩
  have EN : dN ≤ A ^ (15 * 9 ^ g) := Nat.le_trans hNn EV
  have E2N : 2 + dN ≤ A ^ (15 * 9 ^ g + 1) :=
    aAdd b2 (aMono hA1 A2 (Nat.le_trans (by decide : 1 ≤ 6) hW6)) EN
  have Etj : tj ≤ A ^ (1 + (15 * 9 ^ g + 1) + 1) :=
    Nat.le_trans h2j (aAdd b2 (aMul A2 (Nat.le_trans h2N E2N)) (one_le _))
  have Esq : dsq ≤ A ^ ((1 + (15 * 9 ^ g + 1) + 1) + 1) := Nat.le_trans hsq (aMul Etj Ap)
  have W1 : dsq ≤ A ^ (15 * 9 ^ g + 4 + 1) :=
    aMono hA1 Esq (by generalize 9 ^ g = q; exact Nat.le_trans (Nat.le_of_eq (by lib_nat : 1 + (15 * q + 1) + 1 + 1 = 15 * q + 4)) (Nat.le_succ _))
  have W2 : dS ≤ A ^ (15 * 9 ^ g + 4) := aMono hA1 EDS (Nat.le_trans hW6 (Nat.le_add_right _ 4))
  have W3 : dN ≤ A ^ (15 * 9 ^ g + 4) := aMono hA1 EN (Nat.le_add_right _ 4)
  exact Nat.le_trans hm3 (aAdd b2 W1 (aAdd b2 W2 W3))

end LibAccMixedClosedB

#print axioms LibAccMixedClosedB.mixed_bound
