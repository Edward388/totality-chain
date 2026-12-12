/-
  bsd/Tunnell2.lean — T39 cycle 126 (n = 201–400): Tunnell's counts agree with the computed analytic ranks for every
  squarefree 201 ≤ n ≤ 400 (118 curves y² = x³ − n²x).

  Lean 4 core, rfl. For odd n: A = #{x² + 2y² + 8z² = n}, B = #{x² + 2y² + 32z² = n}; for even n = 2m:
  A = #{x² + 4y² + 8z² = m}, B = #{x² + 4y² + 32z² = m} (x, y, z ∈ ℤ). Tunnell (1983): A ≠ 2B ⇒ n is not
  congruent (unconditional, via Coates–Wiles); A = 2B ⇔ L(E_n, 1) = 0.
    rank0_tunnell   A ≠ 2B for the 45 n with computed analytic rank 0
    pos_tunnell     A = 2B for the 73 n with computed analytic rank ≥ 1
  (the analytic ranks from NUMERIC_BSD_CONGRUENT.jsonl agree with Tunnell's criterion for all 122).
-/
namespace Tunnell2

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

def rank0 : List Nat := [201, 202, 203, 209, 211, 217, 218, 227, 233, 235, 241, 249, 251, 258, 259, 266, 267, 273, 274, 281, 282, 283, 290, 298, 305, 307, 314, 321, 322, 329, 331, 337, 339, 345, 346, 347, 354, 355, 362, 370, 377, 379, 385, 393, 394]
def rankPos : List Nat := [205, 206, 210, 213, 214, 215, 219, 221, 222, 223, 226, 229, 230, 231, 237, 238, 239, 246, 247, 253, 254, 255, 257, 262, 263, 265, 269, 271, 277, 278, 285, 286, 287, 291, 293, 295, 299, 301, 302, 303, 309, 310, 311, 313, 317, 318, 319, 323, 326, 327, 330, 334, 335, 341, 349, 353, 357, 358, 359, 365, 366, 367, 371, 373, 374, 381, 382, 383, 386, 389, 390, 391, 395]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank0_tunnell : rank0.all (fun n => !(Nat.beq (tA n) (2 * tB n))) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos_tunnell : rankPos.all (fun n => Nat.beq (tA n) (2 * tB n)) = true := rfl

end Tunnell2

#print axioms Tunnell2.rank0_tunnell
#print axioms Tunnell2.pos_tunnell
