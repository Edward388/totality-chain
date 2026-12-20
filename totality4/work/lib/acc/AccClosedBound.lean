/-
  lib/acc/AccClosedBound.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 closed form): the size bounds
  of AccSymSizeP.acc_sym_short_p in closed form. With the choices of AccClosedField (e + 1 = depth (4B),
  t = 3 depth (2 G S), j = depth (depth (2 #Seeds)), #Seeds = ((N N)^t)^G, N = p^(e+1)) and |slots| S ≤ 3B,
  G ≤ 2d layers, every quantity in the fan-in bound 3^j V k and in the size exponent is at most A^K with
      A = C · depth B,  C = 64 (k + 2)(dE k E + 1)(d + 1)(depth (12 (d + 1)) + 1)(depth (8 (k + 1)) + 1),
      K = 8 · 9^d + 21                                                            (closed_bound).
  C depends only on p = k + 1, the gate exponent E and the depth d; K only on d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccClosedField

namespace LibAccClosedBound
open LibAccClosedArith LibAccClosedField LibAccFqLayer LibAccB3Cube LibAccUnionL LibAccAmpDepth LibAccEvalI
  LibAccPrimeList LibAccLayerDeg LibAccGateDeg

theorem maxN_le_add (a b : Nat) : maxN a b ≤ a + b := by
  unfold maxN
  cases Nat.ble a b with
  | true => exact Nat.le_add_left b a
  | false => exact Nat.le_add_right a b

theorem depth_mono {x y : Nat} (h : x ≤ y) : depth x ≤ depth y :=
  depth_min (Nat.lt_of_le_of_lt h (depth_spec y))

theorem depth_self (y : Nat) : depth y ≤ y := depth_min (lt_pow2 y)

theorem depth_mul (a b : Nat) : depth (a * b) ≤ depth a + depth b := by
  apply depth_min
  have h1 : a * b ≤ a * 2 ^ depth b := Nat.mul_le_mul_left a (le_pow_depth b)
  have h2 : a * 2 ^ depth b < 2 ^ depth a * 2 ^ depth b :=
    Nat.mul_lt_mul_of_pos_right (depth_spec a) (pow_pos' (Nat.zero_lt_succ 1) _)
  rw [pow_add']
  exact Nat.lt_of_le_of_lt h1 h2

theorem le_mul_r (x y : Nat) (hy : 1 ≤ y) : x ≤ x * y :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one x).symm) (Nat.mul_le_mul_left x hy)

theorem le_mul_l (x y : Nat) (hy : 1 ≤ y) : x ≤ y * x :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Nat.mul_le_mul_right x hy)

/-- the constant C. -/
def cC (k E d : Nat) : Nat :=
  64 * (k + 2) * (dE k E + 1) * (d + 1) * (depth (12 * (d + 1)) + 1) * (depth (8 * (k + 1)) + 1)

/-- the exponent K. -/
def kK (d : Nat) : Nat := 8 * 9 ^ d + 21

section
variable (u1 u2 u3 u4 u5 : Nat) (h1 : 1 ≤ u1) (h2 : 1 ≤ u2) (h3 : 1 ≤ u3) (h4 : 1 ≤ u4) (h5 : 1 ≤ u5)
include h1 h2 h3 h4 h5

theorem f0 : 64 ≤ 64 * u1 * u2 * u3 * u4 * u5 :=
  Nat.le_trans (le_mul_r 64 u1 h1) (Nat.le_trans (le_mul_r _ u2 h2) (Nat.le_trans (le_mul_r _ u3 h3)
    (Nat.le_trans (le_mul_r _ u4 h4) (le_mul_r _ u5 h5))))

omit h1 in
theorem f1 : u1 ≤ 64 * u1 * u2 * u3 * u4 * u5 :=
  Nat.le_trans (le_mul_l u1 64 (by decide : 1 ≤ 64)) (Nat.le_trans (le_mul_r _ u2 h2) (Nat.le_trans (le_mul_r _ u3 h3)
    (Nat.le_trans (le_mul_r _ u4 h4) (le_mul_r _ u5 h5))))

omit h2 in
theorem f2 : u2 ≤ 64 * u1 * u2 * u3 * u4 * u5 :=
  Nat.le_trans (le_mul_l u2 (64 * u1) (Nat.mul_le_mul (by decide : 1 ≤ 64) h1)) (Nat.le_trans (le_mul_r _ u3 h3)
    (Nat.le_trans (le_mul_r _ u4 h4) (le_mul_r _ u5 h5)))

omit h5 in
theorem f5 : u5 ≤ 64 * u1 * u2 * u3 * u4 * u5 :=
  le_mul_l u5 (64 * u1 * u2 * u3 * u4)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 64) h1) h2) h3) h4)

omit h3 in
theorem f3_64 : 64 * u3 ≤ 64 * u1 * u2 * u3 * u4 * u5 := by
  have e : 64 * u1 * u2 * u3 * u4 * u5 = 64 * u3 * (u1 * u2 * u4 * u5) := by lib_nat
  rw [e]; exact le_mul_r _ _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h4) h5)

omit h4 in
theorem f4_64 : 64 * u4 ≤ 64 * u1 * u2 * u3 * u4 * u5 := by
  have e : 64 * u1 * u2 * u3 * u4 * u5 = 64 * u4 * (u1 * u2 * u3 * u5) := by lib_nat
  rw [e]; exact le_mul_r _ _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5)

end

theorem sl (l : Nat) (hl : 1 ≤ l) (x : Nat) : x + l ≤ (x + 1) * l :=
  Nat.le_trans (Nat.add_le_add_right (le_mul_r x l hl) l) (Nat.le_of_eq (by lib_nat))

/-- **The base quantities are at most A = C · depth B.** -/
theorem base_le (k E d B : Nat) (hB : 1 ≤ B) :
    2 ≤ cC k E d * depth B ∧ 24 ≤ cC k E d * depth B ∧ k + 1 ≤ cC k E d * depth B ∧ 2 * d ≤ cC k E d * depth B ∧
      dE k E ≤ cC k E d * depth B ∧ depth (4 * B) ≤ cC k E d * depth B ∧
      3 * (depth (12 * (d + 1)) + depth B) ≤ cC k E d * depth B ∧
      depth (8 * (k + 1)) + depth B ≤ cC k E d * depth B := by
  have hl : 1 ≤ depth B := depth_pos hB
  have h4 : depth (4 * B) ≤ 3 + depth B :=
    Nat.le_trans (depth_mul 4 B) (Nat.add_le_add_right (depth_min (by decide : 4 < 2 ^ 3)) _)
  unfold cC
  generalize depth B = l at hl h4
  generalize depth (12 * (d + 1)) = a
  generalize depth (8 * (k + 1)) = b
  generalize dE k E = c
  have one : ∀ x : Nat, 1 ≤ x + 1 := fun x => Nat.le_add_left 1 x
  have g1 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
  have g2 : k + 1 ≤ k + 2 := Nat.le_succ _
  generalize k + 2 = u1 at g1 g2
  have F0 := f0 u1 (c + 1) (d + 1) (a + 1) (b + 1) g1 (one c) (one d) (one a) (one b)
  have F1 := f1 u1 (c + 1) (d + 1) (a + 1) (b + 1) (one c) (one d) (one a) (one b)
  have F2 := f2 u1 (c + 1) (d + 1) (a + 1) (b + 1) g1 (one d) (one a) (one b)
  have F3 := f3_64 u1 (c + 1) (d + 1) (a + 1) (b + 1) g1 (one c) (one a) (one b)
  have F4 := f4_64 u1 (c + 1) (d + 1) (a + 1) (b + 1) g1 (one c) (one d) (one b)
  have F5 := f5 u1 (c + 1) (d + 1) (a + 1) (b + 1) g1 (one c) (one d) (one a)
  generalize 64 * u1 * (c + 1) * (d + 1) * (a + 1) * (b + 1) = P at F0 F1 F2 F3 F4 F5 ⊢
  have hP : P ≤ P * l := le_mul_r P l hl
  refine ⟨Nat.le_trans (by decide : 2 ≤ 64) (Nat.le_trans F0 hP), Nat.le_trans (by decide : 24 ≤ 64) (Nat.le_trans F0 hP),
    Nat.le_trans g2 (Nat.le_trans F1 hP), ?_, Nat.le_trans (Nat.le_succ c) (Nat.le_trans F2 hP), ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul (by decide : 2 ≤ 64) (Nat.le_succ d)) F3) hP
  · have e3 : 3 + l ≤ 64 * l :=
      Nat.le_trans (Nat.add_le_add_right (le_mul_r 3 l hl) l)
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : 3 * l + l = 4 * l)) (Nat.mul_le_mul_right l (by decide : 4 ≤ 64)))
    exact Nat.le_trans h4 (Nat.le_trans e3 (Nat.mul_le_mul_right l F0))
  · have e5 : 3 * (a + l) ≤ 64 * (a + 1) * l :=
      Nat.le_trans (Nat.mul_le_mul_left 3 (sl l hl a))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : 3 * ((a + 1) * l) = 3 * (a + 1) * l))
          (Nat.mul_le_mul_right l (Nat.mul_le_mul_right (a + 1) (by decide : 3 ≤ 64))))
    exact Nat.le_trans e5 (Nat.mul_le_mul_right l F4)
  · exact Nat.le_trans (sl l hl b) (Nat.mul_le_mul_right l F5)

theorem lt_pow_succ {x z : Nat} (h : x ≤ 2 ^ z) : x < 2 ^ (z + 1) := by
  have hP := pow_pos' (Nat.zero_lt_succ 1) z
  have e : 2 ^ (z + 1) = 2 ^ z + 2 ^ z := by show 2 ^ z * 2 = _; generalize 2 ^ z = P; lib_nat
  rw [e]; exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right hP)

theorem eb_le (k t E : Nat) : Eb k t E ≤ t * k + (dE k E + 1) :=
  Nat.le_trans (maxN_le_add _ _) (Nat.add_le_add_left (maxN_le_add _ _) _)

/-- **The closed-form bounds.** -/
theorem closed_bound (k E d B S G e : Nat) (hk : 1 ≤ k) (hB : 1 ≤ B) (hS : S ≤ 3 * B) (hG : G ≤ 2 * d)
    (he : e + 1 = depth (4 * B)) :
    3 ^ depth (depth (2 * ((((k + 1) ^ (e + 1) * (k + 1) ^ (e + 1)) ^ (3 * depth (2 * G * S))) ^ G))) *
        (4 * (Eb k (3 * depth (2 * G * S)) E * (depth 5 + depth (8 * B * (k + 1)) + 1)) * (2 * depth 1 + 4)) ^ (3 ^ G) * k
      ≤ (cC k E d * depth B) ^ kK d ∧
    2 ^ depth (depth (2 * ((((k + 1) ^ (e + 1) * (k + 1) ^ (e + 1)) ^ (3 * depth (2 * G * S))) ^ G))) * depth (k + 1) +
        (depth ((((k + 1) ^ (e + 1) * (k + 1) ^ (e + 1)) ^ (3 * depth (2 * G * S))) ^ G) +
          3 ^ depth (depth (2 * ((((k + 1) ^ (e + 1) * (k + 1) ^ (e + 1)) ^ (3 * depth (2 * G * S))) ^ G))) *
            (depth 5 + k * (4 * (Eb k (3 * depth (2 * G * S)) E * (depth 5 + depth (8 * B * (k + 1)) + 1)) *
              (2 * depth 1 + 4)) ^ (3 ^ G)))
      ≤ (cC k E d * depth B) ^ kK d := by
  obtain ⟨b2, b24, bk1, bd, bdE, b4B, b12, b8⟩ := base_le k E d B hB
  have hd8 : depth (8 * B * (k + 1)) ≤ depth (8 * (k + 1)) + depth B :=
    Nat.le_trans (Nat.le_of_eq (congrArg depth (by lib_nat : 8 * B * (k + 1) = 8 * (k + 1) * B))) (depth_mul _ _)
  have hGS : depth (2 * G * S) ≤ depth (12 * (d + 1)) + depth B := by
    have h1 : 2 * G * S ≤ 12 * (d + 1) * B :=
      Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hG) hS)
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : 2 * (2 * d) * (3 * B) = 12 * d * B))
          (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 12 (Nat.le_succ d))))
    exact Nat.le_trans (depth_mono h1) (depth_mul _ _)
  have hj := j_choice (k + 1) ((((k + 1) ^ (e + 1) * (k + 1) ^ (e + 1)) ^ (3 * depth (2 * G * S))) ^ G)
    (Nat.succ_le_succ hk)
  have hN := pow_le_two (k + 1) (depth (k + 1)) (e + 1) (le_pow_depth (k + 1))
  have h3G : 3 ^ G ≤ 9 ^ d :=
    Nat.le_trans (pw_le_r (by decide : 1 ≤ 3) hG) (Nat.le_of_eq (pow_mul' 3 2 d).symm)
  have hd5 : depth 5 ≤ 3 := depth_min (by decide : 5 < 2 ^ 3)
  have hd1 : depth 1 ≤ 1 := depth_min (by decide : 1 < 2 ^ 1)
  have hdp : depth (k + 1) ≤ k + 1 := depth_self _
  have hEb := eb_le k (3 * depth (2 * G * S)) E
  generalize cC k E d * depth B = A at b2 b24 bk1 bd bdE b4B b12 b8 ⊢
  rw [← he] at b4B
  generalize depth (8 * (k + 1)) + depth B = x8 at hd8 b8
  generalize depth (12 * (d + 1)) + depth B = x12 at hGS b12
  generalize depth (2 * G * S) = m at hGS hj hEb ⊢
  generalize depth (8 * B * (k + 1)) = d8 at hd8 ⊢
  generalize depth (k + 1) = dp at hN hdp ⊢
  generalize (k + 1) ^ (e + 1) = N at hN hj ⊢
  generalize Eb k (3 * m) E = eb at hEb ⊢
  generalize depth 5 = d5 at hd5 ⊢
  generalize depth 1 = d1 at hd1 ⊢
  generalize dE k E = c at bdE hEb
  have hA1 : 1 ≤ A := Nat.le_trans (Nat.le_succ 1) b2
  -- linear bounds
  have aA : ∀ x, x ≤ A → x ≤ A ^ 1 := fun x h => aOne h
  have Ak : k ≤ A ^ 1 := aA _ (Nat.le_trans (Nat.le_succ k) bk1)
  have Ap : dp ≤ A ^ 1 := aA _ (Nat.le_trans hdp bk1)
  have Af : e + 1 ≤ A ^ 1 := aA _ b4B
  have At : 3 * m ≤ A ^ 1 := aA _ (Nat.le_trans (Nat.mul_le_mul_left 3 hGS) b12)
  have AG : G ≤ A ^ 1 := aA _ (Nat.le_trans hG bd)
  have Ac : c ≤ A ^ 1 := aA _ bdE
  have A2 : 2 ≤ A ^ 1 := aA _ b2
  have A1 : 1 ≤ A ^ 1 := aA _ hA1
  have A4 : 4 ≤ A ^ 1 := aA _ (Nat.le_trans (by decide : 4 ≤ 24) b24)
  have A6 : 2 * d1 + 4 ≤ A ^ 1 := aA _ (Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd1) 4)
    (by decide : 2 * 1 + 4 ≤ 24)) b24)
  have A5 : d5 ≤ A ^ 1 := aA _ (Nat.le_trans hd5 (Nat.le_trans (by decide : 3 ≤ 24) b24))
  have A8 : d8 ≤ A ^ 1 := aA _ (Nat.le_trans hd8 b8)
  have one_le : ∀ i, 1 ≤ A ^ i := one_le_pow hA1
  -- Eb and V
  have Eeb : eb ≤ A ^ (1 + 1 + 1) := Nat.le_trans hEb (aAdd b2 (aMul At Ak) (aAdd b2 Ac A1))
  have EY : d5 + d8 + 1 ≤ A ^ (1 + 1 + 1) := aAdd b2 (aAdd b2 A5 A8) (one_le _)
  have Ebase : 4 * (eb * (d5 + d8 + 1)) * (2 * d1 + 4) ≤ A ^ (1 + (3 + 3) + 1) := aMul (aMul A4 (aMul Eeb EY)) A6
  have EV : (4 * (eb * (d5 + d8 + 1)) * (2 * d1 + 4)) ^ (3 ^ G) ≤ A ^ (8 * 9 ^ d) :=
    aMono hA1 (aPow Ebase (3 ^ G)) (Nat.mul_le_mul_left 8 h3G)
  generalize (4 * (eb * (d5 + d8 + 1)) * (2 * d1 + 4)) ^ (3 ^ G) = V at EV ⊢
  -- seeds
  have hNN : N * N ≤ 2 ^ (dp * (e + 1) + dp * (e + 1)) := by rw [pow_add']; exact Nat.mul_le_mul hN hN
  have hSd : ((N * N) ^ (3 * m)) ^ G ≤ 2 ^ ((dp * (e + 1) + dp * (e + 1)) * (3 * m) * G) :=
    pow_le_two _ _ G (pow_le_two _ _ _ hNN)
  generalize ((N * N) ^ (3 * m)) ^ G = Sd at hSd hj ⊢
  have EZ : (dp * (e + 1) + dp * (e + 1)) * (3 * m) * G ≤ A ^ (1 + 1 + 1 + 1 + 1) :=
    aMul (aMul (aAdd b2 (aMul Ap Af) (aMul Ap Af)) At) AG
  generalize (dp * (e + 1) + dp * (e + 1)) * (3 * m) * G = Z at hSd EZ
  have hD : depth (2 * Sd) ≤ Z + 1 + 1 :=
    depth_min (lt_pow_succ (Nat.le_trans (Nat.mul_le_mul_left 2 hSd) (Nat.le_of_eq (by
      show 2 * 2 ^ Z = 2 ^ Z * 2; exact Nat.mul_comm 2 _))))
  have hDS : depth Sd ≤ Z + 1 := depth_min (lt_pow_succ hSd)
  have ED : depth (2 * Sd) ≤ A ^ (5 + 1) :=
    Nat.le_trans hD (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc Z 1 1)) (aAdd b2 EZ (aMono hA1 A2 (by decide))))
  have EDS : depth Sd ≤ A ^ (5 + 1) := Nat.le_trans hDS (aAdd b2 EZ (one_le _))
  obtain ⟨_, h2j, h3j⟩ := hj
  generalize depth (depth (2 * Sd)) = j at h2j h3j ⊢
  generalize depth (2 * Sd) = D at h2j h3j ED
  have E2D : 2 * D + 1 ≤ A ^ (1 + 6 + 1) := aAdd b2 (aMul A2 ED) (one_le _)
  have E2j : 2 ^ j ≤ A ^ 8 := Nat.le_trans h2j E2D
  have E3j : 3 ^ j ≤ A ^ (8 + 8) := Nat.le_trans h3j (aMul E2D E2D)
  have K1 : 8 + 8 + 8 * 9 ^ d + 1 ≤ kK d := by
    unfold kK; generalize 9 ^ d = q
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat : 8 + 8 + 8 * q + 1 = 8 * q + 17)) (Nat.add_le_add_left (by decide) _)
  constructor
  · exact aMono hA1 (aMul (aMul E3j EV) Ak) K1
  · have W1 : 2 ^ j * dp ≤ A ^ (8 * 9 ^ d + 20) :=
      aMono hA1 (aMul E2j Ap) (by generalize 9 ^ d = q; exact Nat.le_trans (by decide : 8 + 1 ≤ 20) (Nat.le_add_left 20 _))
    have W2 : depth Sd ≤ A ^ (8 * 9 ^ d + 19) :=
      aMono hA1 EDS (by generalize 9 ^ d = q; exact Nat.le_trans (by decide : 5 + 1 ≤ 19) (Nat.le_add_left 19 _))
    have W3 : 3 ^ j * (d5 + k * V) ≤ A ^ (8 * 9 ^ d + 19) :=
      aMono hA1 (aMul E3j (aAdd' b2 A5 (aMul Ak EV))) (by generalize 9 ^ d = q; exact Nat.le_of_eq (by lib_nat))
    have W4 := aAdd b2 W2 W3
    exact Nat.le_trans (aAdd b2 W1 W4) (Nat.le_of_eq (by unfold kK; rfl))

end LibAccClosedBound

#print axioms LibAccClosedBound.maxN_le_add
#print axioms LibAccClosedBound.depth_mono
#print axioms LibAccClosedBound.depth_self
#print axioms LibAccClosedBound.depth_mul
#print axioms LibAccClosedBound.le_mul_r
#print axioms LibAccClosedBound.le_mul_l
#print axioms LibAccClosedBound.f0
#print axioms LibAccClosedBound.f1
#print axioms LibAccClosedBound.f2
#print axioms LibAccClosedBound.f5
#print axioms LibAccClosedBound.f3_64
#print axioms LibAccClosedBound.f4_64
#print axioms LibAccClosedBound.sl
#print axioms LibAccClosedBound.base_le
#print axioms LibAccClosedBound.lt_pow_succ
#print axioms LibAccClosedBound.eb_le
#print axioms LibAccClosedBound.closed_bound
