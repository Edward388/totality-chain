/-
  bsd/Tunnell3.lean — T39 cycle 142 (n = 401–600): Tunnell's counts agree with the computed analytic ranks for every
  squarefree 401 ≤ n ≤ 600 (123 curves y² = x³ − n²x).

  Lean 4 core, rfl. For odd n: A = #{x² + 2y² + 8z² = n}, B = #{x² + 2y² + 32z² = n}; for even n = 2m:
  A = #{x² + 4y² + 8z² = m}, B = #{x² + 4y² + 32z² = m} (x, y, z ∈ ℤ). Tunnell (1983): A ≠ 2B ⇒ n is not
  congruent (unconditional, via Coates–Wiles); A = 2B ⇔ L(E_n, 1) = 0.
    rank0_tunnell   A ≠ 2B for the 50 n with computed analytic rank 0
    pos_tunnell     A = 2B for the 73 n with computed analytic rank ≥ 1
  (the analytic ranks from NUMERIC_BSD_CONGRUENT.jsonl agree with Tunnell's criterion for all 122).
-/
namespace Tunnell3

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

def rank0 : List Nat := [401, 402, 403, 409, 411, 417, 418, 419, 427, 433, 435, 443, 449, 451, 458, 466, 467, 473, 474, 481, 482, 483, 489, 491, 497, 498, 499, 506, 515, 521, 523, 530, 537, 538, 545, 547, 553, 554, 555, 562, 563, 569, 570, 571, 577, 579, 586, 587, 593, 595]
def rankPos : List Nat := [406, 407, 410, 413, 415, 421, 422, 426, 429, 430, 431, 434, 437, 438, 439, 442, 445, 446, 447, 453, 454, 455, 457, 461, 462, 463, 465, 469, 470, 471, 478, 479, 485, 487, 493, 494, 501, 502, 503, 505, 509, 510, 511, 514, 517, 518, 519, 526, 527, 533, 534, 535, 541, 542, 543, 546, 551, 557, 559, 561, 565, 566, 573, 574, 581, 582, 583, 589, 590, 591, 597, 598, 599]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank0_tunnell : rank0.all (fun n => !(Nat.beq (tA n) (2 * tB n))) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos_tunnell : rankPos.all (fun n => Nat.beq (tA n) (2 * tB n)) = true := rfl

end Tunnell3

#print axioms Tunnell3.rank0_tunnell
#print axioms Tunnell3.pos_tunnell
