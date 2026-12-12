/-
  lang/Euc7Gap — T49 (ℓ = 7, Euclid step 5): **the cut bound in ℕ**. Seven sorted points with inner gaps d_1..d_6
  and outer gap g ≥ d_k (d_k + e_k = g): P + W + 6g² = 6(Σd + g)², P the sum of squared pairwise distances, W ≥ 0
  (Euc7Cut.cut_ident read in ℕ), so P < 6(Σd + g)² when g ≥ 1.
    gap7, gap7_lt
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Euc7Cut
import lib.Semi

namespace Euc7Gap

def P7 (d1 d2 d3 d4 d5 d6 : Nat) : Nat :=
  (d1) * (d1) +
      (d1 + d2) * (d1 + d2) +
      (d1 + d2 + d3) * (d1 + d2 + d3) +
      (d1 + d2 + d3 + d4) * (d1 + d2 + d3 + d4) +
      (d1 + d2 + d3 + d4 + d5) * (d1 + d2 + d3 + d4 + d5) +
      (d1 + d2 + d3 + d4 + d5 + d6) * (d1 + d2 + d3 + d4 + d5 + d6) +
      (d2) * (d2) +
      (d2 + d3) * (d2 + d3) +
      (d2 + d3 + d4) * (d2 + d3 + d4) +
      (d2 + d3 + d4 + d5) * (d2 + d3 + d4 + d5) +
      (d2 + d3 + d4 + d5 + d6) * (d2 + d3 + d4 + d5 + d6) +
      (d3) * (d3) +
      (d3 + d4) * (d3 + d4) +
      (d3 + d4 + d5) * (d3 + d4 + d5) +
      (d3 + d4 + d5 + d6) * (d3 + d4 + d5 + d6) +
      (d4) * (d4) +
      (d4 + d5) * (d4 + d5) +
      (d4 + d5 + d6) * (d4 + d5 + d6) +
      (d5) * (d5) +
      (d5 + d6) * (d5 + d6) +
      (d6) * (d6)

def W7 (d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 g : Nat) : Nat :=
  2 * (d1 * d2) +
      4 * (d1 * d3) +
      6 * (d1 * d4) +
      8 * (d1 * d5) +
      10 * (d1 * d6) +
      12 * (d1 * g) +
      4 * (d2 * e2) +
      4 * (d2 * e3) +
      4 * (d2 * d5) +
      8 * (d2 * d6) +
      4 * (d2 * g) +
      6 * (d3 * e3) +
      6 * (d3 * e4) +
      6 * (d3 * d6) +
      6 * (d4 * e4) +
      4 * (d4 * e5) +
      4 * (d4 * d6) +
      2 * (d4 * g) +
      4 * (d5 * e5) +
      2 * (d5 * d6) +
      8 * (d5 * g) +
      12 * (d6 * g)

theorem gap7 (d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 g : Nat) (h2 : d2 + e2 = g) (h3 : d3 + e3 = g) (h4 : d4 + e4 = g)
    (h5 : d5 + e5 = g) :
    P7 d1 d2 d3 d4 d5 d6 + W7 d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 g + 6 * (g * g) = 6 * ((d1 + d2 + d3 + d4 + d5 + d6 + g) * (d1 + d2 + d3 + d4 + d5 + d6 + g)) := by
  apply Int.ofNat.inj
  have i2 : Int.ofNat e2 = Int.ofNat g - Int.ofNat d2 := by
    rw [← h2]
    show Int.ofNat e2 = (Int.ofNat d2 + Int.ofNat e2) - Int.ofNat d2
    lib_int
  have i3 : Int.ofNat e3 = Int.ofNat g - Int.ofNat d3 := by
    rw [← h3]
    show Int.ofNat e3 = (Int.ofNat d3 + Int.ofNat e3) - Int.ofNat d3
    lib_int
  have i4 : Int.ofNat e4 = Int.ofNat g - Int.ofNat d4 := by
    rw [← h4]
    show Int.ofNat e4 = (Int.ofNat d4 + Int.ofNat e4) - Int.ofNat d4
    lib_int
  have i5 : Int.ofNat e5 = Int.ofNat g - Int.ofNat d5 := by
    rw [← h5]
    show Int.ofNat e5 = (Int.ofNat d5 + Int.ofNat e5) - Int.ofNat d5
    lib_int
  show (Int.ofNat d1) * (Int.ofNat d1) + (Int.ofNat d1 + Int.ofNat d2) * (Int.ofNat d1 + Int.ofNat d2) + (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3) * (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3) + (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4) * (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4) + (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5) * (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5) + (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) * (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) + (Int.ofNat d2) * (Int.ofNat d2) + (Int.ofNat d2 + Int.ofNat d3) * (Int.ofNat d2 + Int.ofNat d3) + (Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4) * (Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4) + (Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5) * (Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5) + (Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) * (Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) + (Int.ofNat d3) * (Int.ofNat d3) + (Int.ofNat d3 + Int.ofNat d4) * (Int.ofNat d3 + Int.ofNat d4) + (Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5) * (Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5) + (Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) * (Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) + (Int.ofNat d4) * (Int.ofNat d4) + (Int.ofNat d4 + Int.ofNat d5) * (Int.ofNat d4 + Int.ofNat d5) + (Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) * (Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6) + (Int.ofNat d5) * (Int.ofNat d5) + (Int.ofNat d5 + Int.ofNat d6) * (Int.ofNat d5 + Int.ofNat d6) + (Int.ofNat d6) * (Int.ofNat d6) + (2 * (Int.ofNat d1 * Int.ofNat d2) + 4 * (Int.ofNat d1 * Int.ofNat d3) + 6 * (Int.ofNat d1 * Int.ofNat d4) + 8 * (Int.ofNat d1 * Int.ofNat d5) + 10 * (Int.ofNat d1 * Int.ofNat d6) + 12 * (Int.ofNat d1 * Int.ofNat g) + 4 * (Int.ofNat d2 * Int.ofNat e2) + 4 * (Int.ofNat d2 * Int.ofNat e3) + 4 * (Int.ofNat d2 * Int.ofNat d5) + 8 * (Int.ofNat d2 * Int.ofNat d6) + 4 * (Int.ofNat d2 * Int.ofNat g) + 6 * (Int.ofNat d3 * Int.ofNat e3) + 6 * (Int.ofNat d3 * Int.ofNat e4) + 6 * (Int.ofNat d3 * Int.ofNat d6) + 6 * (Int.ofNat d4 * Int.ofNat e4) + 4 * (Int.ofNat d4 * Int.ofNat e5) + 4 * (Int.ofNat d4 * Int.ofNat d6) + 2 * (Int.ofNat d4 * Int.ofNat g) + 4 * (Int.ofNat d5 * Int.ofNat e5) + 2 * (Int.ofNat d5 * Int.ofNat d6) + 8 * (Int.ofNat d5 * Int.ofNat g) + 12 * (Int.ofNat d6 * Int.ofNat g)) + 6 * (Int.ofNat g * Int.ofNat g) = 6 * ((Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6 + Int.ofNat g) * (Int.ofNat d1 + Int.ofNat d2 + Int.ofNat d3 + Int.ofNat d4 + Int.ofNat d5 + Int.ofNat d6 + Int.ofNat g))
  rw [i2, i3, i4, i5]
  lib_int

theorem gap7_lt (d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 g : Nat) (h2 : d2 + e2 = g) (h3 : d3 + e3 = g) (h4 : d4 + e4 = g)
    (h5 : d5 + e5 = g) (hg : 1 ≤ g) :
    P7 d1 d2 d3 d4 d5 d6 < 6 * ((d1 + d2 + d3 + d4 + d5 + d6 + g) * (d1 + d2 + d3 + d4 + d5 + d6 + g)) := by
  rw [← gap7 d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 g h2 h3 h4 h5]
  match g, hg with
  | g' + 1, _ =>
    have e : P7 d1 d2 d3 d4 d5 d6 + W7 d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 (g' + 1) + 6 * ((g' + 1) * (g' + 1))
        = (P7 d1 d2 d3 d4 d5 d6 + 1) + (W7 d1 d2 d3 d4 d5 d6 e2 e3 e4 e5 (g' + 1) + 6 * (g' * g') + 12 * g' + 5) := by
      lib_nat
    show P7 d1 d2 d3 d4 d5 d6 + 1 ≤ _
    rw [e]
    exact Nat.le_add_right _ _

end Euc7Gap

#print axioms Euc7Gap.P7
#print axioms Euc7Gap.W7
#print axioms Euc7Gap.gap7
#print axioms Euc7Gap.gap7_lt
