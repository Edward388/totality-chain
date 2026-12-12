/-
  hodge/SeedFamGHIndec.lean — T41 cycle 1914 (goal G864, indecomposability): the seed families
    G(36K) = {1, 6K − 1, 24K + 1, 24K + 2, 36K − 3},   H(36K) = {1, 12K + 1, 24K + 1, 18K + 3, 36K − 6}
  have no balanced splitting for any K ≥ 1. With K = r + 1 every entry is α + β·r with α < 36, β ≤ 36, and every
  splitting already fails the Hodge condition at t = 1 (APPairIrrGen.indec_lin: a linear identity in r with
  incompatible coefficients, checked by rfl on (α, β)).

  Lean 4 core plus hodge/APPairIrrGen, hodge/SeedFamGH, lib/Semi (lib_nat); no axioms.
-/
import hodge.APPairIrrGen
import hodge.SeedFamGH

namespace SeedFamGHIndec
open Indecomp APPairIrrGen SeedFamGH

def coG : List (Nat × Nat) := [(1, 0), (5, 6), (25, 24), (26, 24), (33, 36)]
def coH : List (Nat × Nat) := [(1, 0), (13, 12), (25, 24), (21, 18), (30, 36)]

theorem coG_small : coG.all (small 36 36) = true := rfl
theorem coH_small : coH.all (small 36 36) = true := rfl
theorem coG_splits : (splitsG coG).all (chkSplit 36 36) = true := rfl
theorem coH_splits : (splitsG coH).all (chkSplit 36 36) = true := rfl

theorem sub_eq (a b c : Nat) (h : a = c + b) : a - b = c := by
  rw [h]; exact ModHand.add_sub' c b

theorem gR (r : Nat) : G (r + 1) = coG.map (ev r) := by
  unfold G
  show [1, 6 * (r + 1) - 1, 24 * (r + 1) + 1, 24 * (r + 1) + 2, 36 * (r + 1) - 3]
    = [1 + 0 * r, 5 + 6 * r, 25 + 24 * r, 26 + 24 * r, 33 + 36 * r]
  rw [sub_eq (6 * (r + 1)) 1 (5 + 6 * r) (by lib_nat), sub_eq (36 * (r + 1)) 3 (33 + 36 * r) (by lib_nat),
    show 1 + 0 * r = 1 by lib_nat, show 24 * (r + 1) + 1 = 25 + 24 * r by lib_nat,
    show 24 * (r + 1) + 2 = 26 + 24 * r by lib_nat]

theorem hR (r : Nat) : H (r + 1) = coH.map (ev r) := by
  unfold H
  show [1, 12 * (r + 1) + 1, 24 * (r + 1) + 1, 18 * (r + 1) + 3, 36 * (r + 1) - 6]
    = [1 + 0 * r, 13 + 12 * r, 25 + 24 * r, 21 + 18 * r, 30 + 36 * r]
  rw [sub_eq (36 * (r + 1)) 6 (30 + 36 * r) (by lib_nat),
    show 1 + 0 * r = 1 by lib_nat, show 12 * (r + 1) + 1 = 13 + 12 * r by lib_nat,
    show 24 * (r + 1) + 1 = 25 + 24 * r by lib_nat, show 18 * (r + 1) + 3 = 21 + 18 * r by lib_nat]

/-- **G(36K) is indecomposable for every K ≥ 1.** -/
theorem g_indec : ∀ K : Nat, 0 < K → indec (36 * K) (G K) = true
  | 0, hK => absurd hK (Nat.lt_irrefl 0)
  | r + 1, _ => by
    rw [gR r, show 36 * (r + 1) = 34 + 36 * r + 2 by lib_nat]
    exact indec_lin (34 + 36 * r) 36 36 r (by lib_nat) coG coG_small coG_splits

/-- **H(36K) is indecomposable for every K ≥ 1.** -/
theorem h_indec : ∀ K : Nat, 0 < K → indec (36 * K) (H K) = true
  | 0, hK => absurd hK (Nat.lt_irrefl 0)
  | r + 1, _ => by
    rw [hR r, show 36 * (r + 1) = 34 + 36 * r + 2 by lib_nat]
    exact indec_lin (34 + 36 * r) 36 36 r (by lib_nat) coH coH_small coH_splits

end SeedFamGHIndec

#print axioms SeedFamGHIndec.coG_small
#print axioms SeedFamGHIndec.coH_small
#print axioms SeedFamGHIndec.coG_splits
#print axioms SeedFamGHIndec.coH_splits
#print axioms SeedFamGHIndec.sub_eq
#print axioms SeedFamGHIndec.gR
#print axioms SeedFamGHIndec.hR
#print axioms SeedFamGHIndec.g_indec
#print axioms SeedFamGHIndec.h_indec
