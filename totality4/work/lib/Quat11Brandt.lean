/-
  lib/Quat11Brandt.lean — T46 shared library (G2188, for agent1 T51/G4 (E1b-ii)): the first row of the Brandt
  matrices B(2), B(3) of the level-11 order Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1), in one statement.
    p = 2: the left ideals of norm 2 are Λg₀ + 2Λ, Λg₁ + 2Λ, Λg₂ + 2Λ (g₀ = 1 + j, g₁ = θ + j, g₂ = 1 + θj),
           pairwise different; the first is principal (= Λ(1 + j)), the other two contain no element of norm 2
           (B₁₁(2) = 1, B₁₂(2) = 2).
    p = 3: the left ideals of norm 3 are Λθ + 3Λ, Λ(θ − 1) + 3Λ (principal) and Λ(θ ± θj) + 3Λ (no element of
           norm 3), pairwise different (B₁₁(3) = 2, B₁₂(3) = 2).
  Assembled from lib/Quat11Ideals2, Quat11Ideals3, Quat11Prin, Quat11Prin3, Quat11NonPrin, Quat11NonPrin3.
  Lean 4 core only, no axioms.
-/
import lib.Quat11Ideals3

namespace LibQuat11Brandt
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin
  LibQuat11Orb3 LibQuat11NonPrin3 LibQuat11Prin LibQuat11Prin3 LibQuat11Ideals2 LibQuat11Ideals3

def Princ (g : El) (m : El) : Prop :=
  ∀ y z : El, ∃ w : El, padd L11 (qm L11 cc y g) (qm L11 cc m z) = qm L11 cc w g

def NoNorm (g m : El) (n : Int) : Prop :=
  ∀ y z : El, ∀ {a b d e : Int}, en a b + en d e = n → padd L11 (qm L11 cc y g) (qm L11 cc m z) ≠ ((a, b), (d, e))

/-- **Brandt row, p = 2.** -/
theorem row2 :
    (∀ x0, x0 ∈ box2 → evenB x0 = true → nzB x0 = true →
      ∃ g, (g = g0 ∨ g = g1 ∨ g = g2) ∧ ∀ w, (Mem x0 w → Mem g w) ∧ (Mem g w → Mem x0 w))
    ∧ (¬ Mem g0 g1 ∧ ¬ Mem g0 g2 ∧ ¬ Mem g1 g0 ∧ ¬ Mem g1 g2 ∧ ¬ Mem g2 g0 ∧ ¬ Mem g2 g1)
    ∧ Princ g0 two ∧ NoNorm g1 two 2 ∧ NoNorm g2 two 2 :=
  ⟨fun _ hx he hz => classify hx he hz, distinct,
   fun y z => ⟨_, prin y z⟩, fun y z _ _ _ _ h => no_norm2_1 y z h, fun y z _ _ _ _ h => no_norm2_2 y z h⟩

/-- **Brandt row, p = 3.** -/
theorem row3 :
    (∀ x0, x0 ∈ box3 → d3B x0 = true → nzB x0 = true →
      ∃ g, (g = th ∨ g = th1 ∨ g = xa ∨ g = xb) ∧ ∀ w, (Mem3 x0 w → Mem3 g w) ∧ (Mem3 g w → Mem3 x0 w))
    ∧ Princ th three ∧ Princ th1 three ∧ NoNorm xa three 3 ∧ NoNorm xb three 3 :=
  ⟨fun _ hx hd hz => classify3 hx hd hz,
   fun y z => ⟨_, prin_a y z⟩, fun y z => ⟨_, prin_b y z⟩,
   fun y z _ _ _ _ h => no_norm3_a y z h, fun y z _ _ _ _ h => no_norm3_b y z h⟩

theorem row3_distinct : ¬ Mem3 th th1 ∧ ¬ Mem3 th xa ∧ ¬ Mem3 th1 xb ∧ ¬ Mem3 xa xb :=
  ⟨not_mem3 (by decide), not_mem3 (by decide), not_mem3 (by decide), not_mem3 (by decide)⟩

end LibQuat11Brandt

#print axioms LibQuat11Brandt.row2
#print axioms LibQuat11Brandt.row3
#print axioms LibQuat11Brandt.row3_distinct
