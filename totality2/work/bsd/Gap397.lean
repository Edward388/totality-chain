/-
  bsd/Gap397.lean — T39 cycle 193: the three squarefree n never computed before, n = 397, 398, 399.

  Lean 4 core plus bsd/MonskyCheck (s2), rfl. a2_cong397 (NUMERIC_BSD_CONGRUENT_GAP.jsonl): analytic rank 1 for all
  three (n ≡ 5, 6, 7 mod 8: root number −1). Checked here:
    parity_gap    r = 1 odd and n mod 8 ∈ {5, 6, 7}
    tunnell_gap   A = 2B (both 0, as TunnellMod8 predicts), i.e. L(E_n, 1) = 0
    monsky_gap    s₂(n) = 1 = r (rank ≤ s₂, same parity; Ш[2] = 0 if the rank is 1)
  With ParityCheck, ParityCheck2 the parity check now covers all 608 squarefree n ≤ 1000.
-/
import bsd.MonskyCheck

namespace Gap397
open MonskyCheck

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

def gap : List (Nat × Nat) := [(397, 1), (398, 1), (399, 1)]

def odd8 (n : Nat) : Bool := Nat.beq (n % 8) 5 || Nat.beq (n % 8) 6 || Nat.beq (n % 8) 7

theorem parity_gap : gap.all (fun (n, r) => Bool.beq (Nat.beq (r % 2) 1) (odd8 n)) = true := rfl

set_option maxRecDepth 100000 in
theorem tunnell_gap : gap.all (fun (n, _) => Nat.beq (tA n) (2 * tB n)) = true := rfl

set_option maxRecDepth 100000 in
theorem monsky_gap : gap.all (fun (n, r) => Nat.beq (s2 n) r) = true := rfl

end Gap397

#print axioms Gap397.parity_gap
#print axioms Gap397.tunnell_gap
#print axioms Gap397.monsky_gap
