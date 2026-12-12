/-
  bsd/Tunnell4.lean — T39 cycle 154 (n = 601–800): Tunnell's counts agree with the computed analytic ranks for every
  squarefree 601 ≤ n ≤ 800 (123 curves y² = x³ − n²x).

  Lean 4 core, rfl. For odd n: A = #{x² + 2y² + 8z² = n}, B = #{x² + 2y² + 32z² = n}; for even n = 2m:
  A = #{x² + 4y² + 8z² = m}, B = #{x² + 4y² + 32z² = m} (x, y, z ∈ ℤ). Tunnell (1983): A ≠ 2B ⇒ n is not
  congruent (unconditional, via Coates–Wiles); A = 2B ⇔ L(E_n, 1) = 0.
    rank0_tunnell   A ≠ 2B for the 53 n with computed analytic rank 0
    pos_tunnell     A = 2B for the 70 n with computed analytic rank ≥ 1
  (the analytic ranks from NUMERIC_BSD_CONGRUENT4.jsonl agree with Tunnell's criterion for all 123).
-/
namespace Tunnell4

def w (x : Nat) : Nat := if x = 0 then 1 else 2

def isqrt (n : Nat) : Nat := go n (n + 1)
where go (n : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => if (f + 1) * (f + 1) ≤ n then f + 1 else go n f

/-- #{(x, y, z) ∈ ℤ³ : x² + b y² + c z² = n} -/
def cnt (n b c : Nat) : Nat :=
  let r := isqrt n + 1
  (List.range r).foldl (fun s x => (List.range r).foldl (fun s y => (List.range r).foldl (fun s z =>
    if x * x + b * (y * y) + c * (z * z) = n then s + w x * w y * w z else s) s) s) 0

def tA (n : Nat) : Nat := if n % 2 = 1 then cnt n 2 8 else cnt (n / 2) 4 8
def tB (n : Nat) : Nat := if n % 2 = 1 then cnt n 2 32 else cnt (n / 2) 4 32

def rank0 : List Nat := [601, 610, 611, 617, 618, 619, 626, 627, 633, 634, 635, 641, 642, 643, 649, 659, 665, 667, 673, 681, 682, 683, 690, 691, 697, 698, 699, 705, 706, 707, 713, 714, 715, 730, 737, 739, 745, 746, 753, 754, 755, 762, 763, 769, 770, 771, 778, 779, 785, 786, 787, 794, 795]
def rankPos : List Nat := [602, 606, 607, 609, 613, 614, 615, 622, 623, 629, 631, 638, 645, 646, 647, 651, 653, 654, 655, 658, 661, 662, 663, 669, 670, 671, 674, 677, 678, 679, 685, 687, 689, 694, 695, 701, 703, 709, 710, 717, 718, 719, 721, 723, 727, 731, 733, 734, 741, 742, 743, 749, 751, 757, 758, 759, 761, 766, 767, 773, 777, 781, 782, 789, 790, 791, 793, 797, 798, 799]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank0_tunnell : rank0.all (fun n => !(Nat.beq (tA n) (2 * tB n))) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos_tunnell : rankPos.all (fun n => Nat.beq (tA n) (2 * tB n)) = true := rfl

end Tunnell4

#print axioms Tunnell4.rank0_tunnell
#print axioms Tunnell4.pos_tunnell
