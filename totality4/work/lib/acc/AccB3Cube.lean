/-
  lib/acc/AccB3Cube.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 closed form): the log-scale fold
  recursion DLu (AccB3Base) in closed form. If every layer bound has degree part ≤ X and depth (5 · norm part) ≤ X
  (BX X T Bd, X ≥ 1), then with u = 2 l + 3 + D one step gives 4 X u' ≤ (4 X u)^3, so after |T| layers
      4 X (2 · (DLu T Bd D l).2 + 3 + (DLu T Bd D l).1) ≤ (4 X (2 l + 3 + D))^(3^|T|)      (dlu_cube).
    pow_add', pow_cube       v^(a+b) = v^a v^b;  (v v v)^m = v^(3 m)
    step_cube                one folding step: 4 X u' ≤ (4 X u)^3
    BX, dlu_cube             the closed form over all layers
    dn_cube                  DNfun2 from (1, 1): degree and depth of the norm ≤ (4 X (2 depth 1 + 4))^(3^|T|)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShortSize

namespace LibAccB3Cube
open LibAccAmpDepth LibAccFold2 LibAccDepthLog LibAccDepthBd LibAccDNBound LibAccDepthSeed LibAccSeedPrefix LibAccB3Base
  LibAccLayerC

theorem pow_add' (v a : Nat) : ∀ b, v ^ (a + b) = v ^ a * v ^ b
  | 0 => by show v ^ a = v ^ a * 1; rw [Nat.mul_one]
  | b + 1 => by
    show v ^ (a + b) * v = v ^ a * (v ^ b * v)
    rw [pow_add' v a b]; generalize v ^ a = A; generalize v ^ b = B; lib_nat

theorem pow_cube (v : Nat) : ∀ m, (v * v * v) ^ m = v ^ (3 * m)
  | 0 => rfl
  | m + 1 => by
    show (v * v * v) ^ m * (v * v * v) = v ^ (3 * m) * v * v * v
    rw [pow_cube v m]; generalize v ^ (3 * m) = A; lib_nat

/-- **One folding step in closed form.** -/
theorem step_cube (X l D E δ : Nat) (hX : 1 ≤ X) (hE : E ≤ X) (hδ : δ ≤ X) :
    4 * X * (2 * (l + (2 * l + 3) * (2 * l + 3) * D * δ) + 3 + D * ((2 * l + 3) * (2 * l + 3) * E)) ≤
      4 * X * (2 * l + 3 + D) * (4 * X * (2 * l + 3 + D)) * (4 * X * (2 * l + 3 + D)) := by
  have e1 : 2 * (l + (2 * l + 3) * (2 * l + 3) * D * δ) + 3 + D * ((2 * l + 3) * (2 * l + 3) * E) =
      (2 * l + 3) + 2 * ((2 * l + 3) * (2 * l + 3) * D * δ) + D * ((2 * l + 3) * (2 * l + 3) * E) := by lib_nat
  have ha1 : 1 ≤ 2 * l + 3 := Nat.le_add_left 1 (2 * l + 2)
  rw [e1]
  generalize 2 * l + 3 = a at ha1 ⊢
  generalize hu : a + D = u
  have ha : a ≤ u := by rw [← hu]; exact Nat.le_add_right _ _
  have hD : D ≤ u := by rw [← hu]; exact Nat.le_add_left _ _
  have hu1 : 1 ≤ u := Nat.le_trans ha1 ha
  have hW1 : D * (a * a * E) ≤ u * u * u * X := by
    refine Nat.le_trans (Nat.mul_le_mul hD (Nat.mul_le_mul (Nat.mul_le_mul ha ha) hE)) (Nat.le_of_eq ?_); lib_nat
  have hW2 : a * a * D * δ ≤ u * u * u * X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha ha) hD) hδ
  have hW3 : u ≤ u * u * u * X := by
    have h1 : 1 ≤ u * u * X := Nat.mul_le_mul (Nat.mul_le_mul hu1 hu1) hX
    refine Nat.le_trans (Nat.le_of_eq (Nat.mul_one u).symm) (Nat.le_trans (Nat.mul_le_mul_left u h1) (Nat.le_of_eq ?_))
    lib_nat
  generalize hWd : u * u * u * X = W at hW1 hW2 hW3
  have h4 : a + 2 * (a * a * D * δ) + D * (a * a * E) ≤ 4 * W := by
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_trans ha hW3) (Nat.mul_le_mul_left 2 hW2)) hW1)
      (Nat.le_of_eq ?_); lib_nat
  refine Nat.le_trans (Nat.mul_le_mul_left (4 * X) h4) ?_
  rw [← hWd]
  have h5 : 4 * X * (4 * (u * u * u * X)) * 1 ≤ 4 * X * (4 * (u * u * u * X)) * (4 * X) :=
    Nat.mul_le_mul_left _ (Nat.le_trans hX (Nat.le_trans (Nat.le_add_left X (3 * X)) (Nat.le_of_eq (by lib_nat))))
  refine Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans h5 (Nat.le_of_eq ?_))
  lib_nat

/-- every layer bound: degree part ≤ X and depth (5 · norm part) ≤ X. -/
def BX (X : Nat) : List Lay → List (Nat × Nat) → Prop
  | [], _ => True
  | _ :: T, Bd => (hdB Bd).1 ≤ X ∧ depth (5 * (hdB Bd).2) ≤ X ∧ BX X T (tlB Bd)

/-- **The log-scale fold recursion in closed form.** -/
theorem dlu_cube (X : Nat) (hX : 1 ≤ X) : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D l : Nat), BX X T Bd →
    4 * X * (2 * (DLu T Bd D l).2 + 3 + (DLu T Bd D l).1) ≤ (4 * X * (2 * l + 3 + D)) ^ (3 ^ T.length)
  | [], _, D, l, _ => by
    show 4 * X * (2 * l + 3 + D) ≤ 1 * (4 * X * (2 * l + 3 + D)); rw [Nat.one_mul]; exact Nat.le_refl _
  | _ :: T, Bd, D, l, ⟨hE, hδ, hT⟩ => by
    have ih := dlu_cube X hX T (tlB Bd) (D * ((2 * l + 3) * (2 * l + 3) * (hdB Bd).1))
      (l + (2 * l + 3) * (2 * l + 3) * D * depth (5 * (hdB Bd).2)) hT
    have hs := LibAccFqLayer.pow_le (step_cube X l D (hdB Bd).1 (depth (5 * (hdB Bd).2)) hX hE hδ) (3 ^ T.length)
    rw [pow_cube] at hs
    show _ ≤ (4 * X * (2 * l + 3 + D)) ^ (3 ^ T.length * 3)
    rw [Nat.mul_comm (3 ^ T.length) 3]
    exact Nat.le_trans ih hs

/-- **The fold bounds from a unit start in closed form.** -/
theorem dn_cube (X : Nat) (hX : 1 ≤ X) (T : List Lay) (Bd : List (Nat × Nat)) (hB : B1 Bd) (hT : BX X T Bd) :
    (DNfun2 T Bd 1 1).1 ≤ (4 * X * (2 * depth 1 + 4)) ^ (3 ^ T.length) ∧
    depth (DNfun2 T Bd 1 1).2 ≤ (4 * X * (2 * depth 1 + 4)) ^ (3 ^ T.length) := by
  have h1 := dnfun2_le T Bd 1 1 1 1 hB (Nat.le_refl 1) (Nat.le_refl 1)
  have h2 := dlu_le T Bd 1 1 1 (depth 1) (Nat.le_refl 1) (Nat.le_refl _)
  have h3 := dlu_cube X hX T Bd 1 (depth 1) hT
  have e : 2 * depth 1 + 3 + 1 = 2 * depth 1 + 4 := rfl
  rw [e] at h3
  generalize (DLu T Bd 1 (depth 1)).1 = a at h2 h3
  generalize (DLu T Bd 1 (depth 1)).2 = b at h2 h3
  have hX4 : 1 ≤ 4 * X := Nat.le_trans hX (Nat.le_trans (Nat.le_add_left X (3 * X)) (Nat.le_of_eq (by lib_nat)))
  have ha : a ≤ 4 * X * (2 * b + 3 + a) :=
    Nat.le_trans (Nat.le_add_left a (2 * b + 3)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hX4))
  have hb : b ≤ 4 * X * (2 * b + 3 + a) := by
    refine Nat.le_trans (Nat.le_add_right b (b + 3 + a)) (Nat.le_trans (Nat.le_of_eq (by lib_nat : b + (b + 3 + a) = 1 * (2 * b + 3 + a)))
      (Nat.mul_le_mul_right _ hX4))
  exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans ha h3)),
    Nat.le_trans (depth_mono h1.2) (Nat.le_trans h2.2 (Nat.le_trans hb h3))⟩

end LibAccB3Cube

#print axioms LibAccB3Cube.pow_add'
#print axioms LibAccB3Cube.pow_cube
#print axioms LibAccB3Cube.step_cube
#print axioms LibAccB3Cube.dlu_cube
#print axioms LibAccB3Cube.dn_cube
