/-
  lib/acc/AccFull1Chk.lean — T46 shared library, P vs NP cell 5' (round 1244, finite part of the one-full-gate case).
  Six inputs pairwise read by no common small gate, plus one weight-1 gate on all inputs (on unless the count of
  ones is cs mod 6): chk6, for every base count k mod 12, every threshold cs and every nondecreasing choice of six
  steps in Z/6, two subsets with different second count bits give the same gate count mod 6; chk5, five need not.
  Reachability is tracked per count mod 12 (structure S12 of B6 blocks). Steps are enumerated in nondecreasing order;
  the semantic part must sort the steps (Sat is invariant under swapping two steps).
  Lean 4 core only, kernel decision, no axioms.
-/
import lib.acc.AccIndep6Chk
namespace LibAccFull1Chk
open LibAccIndep6Chk (B6 rot1 rotN orB meet e6)

/-- Twelve blocks of reachable values mod 6, by count of ones mod 12. -/
structure S12 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : B6)

def getS (s : S12) : Nat → B6
  | 0 => s.b0
  | j + 1 => getS ⟨s.b1, s.b2, s.b3, s.b4, s.b5, s.b6, s.b7, s.b8, s.b9, s.b10, s.b11, e6⟩ j

/-- Add one input with step d. -/
def step (s : S12) (d : Nat) : S12 :=
  ⟨orB s.b0 (rotN d s.b11), orB s.b1 (rotN d s.b0), orB s.b2 (rotN d s.b1), orB s.b3 (rotN d s.b2),
   orB s.b4 (rotN d s.b3), orB s.b5 (rotN d s.b4), orB s.b6 (rotN d s.b5), orB s.b7 (rotN d s.b6),
   orB s.b8 (rotN d s.b7), orB s.b9 (rotN d s.b8), orB s.b10 (rotN d s.b9), orB s.b11 (rotN d s.b10)⟩

/-- Second count bit by count mod 4. -/
def b2t (r : Nat) : Bool := r % 4 == 2 || r % 4 == 3

/-- The full weight-1 gate with threshold cs adds 1 unless the count is cs mod 6. -/
def gt (cs r : Nat) : Nat := if r % 6 == cs then 0 else 1

def uni (s : S12) (k cs : Nat) (β : Bool) : Nat → B6
  | 0 => e6
  | j + 1 => orB (uni s k cs β j) (cond (b2t (k + j) == β) (rotN (gt cs (k + j)) (getS s j)) e6)

def conf (s : S12) (k cs : Nat) : Bool := meet (uni s k cs true 12) (uni s k cs false 12)

def allCS (s : S12) (k : Nat) : Nat → Bool
  | 0 => true
  | cs + 1 => conf s k cs && allCS s k cs

def allK (s : S12) : Nat → Bool
  | 0 => true
  | k + 1 => allCS s k 6 && allK s k

def allD (f : Nat → S12 → Bool) (s : S12) : Nat → Nat → Bool
  | _, 0 => true
  | d, m + 1 => f d (step s d) && allD f s (d + 1) m

/-- Steps chosen in nondecreasing order: the next step is at least lo (lo, lo + 1, ..., 5). -/
def allC : Nat → Nat → S12 → Bool
  | 0, _, s => allK s 12
  | n + 1, lo, s => allD (allC n) s lo (6 - lo)

def st0 : S12 := ⟨⟨true, false, false, false, false, false⟩, e6, e6, e6, e6, e6, e6, e6, e6, e6, e6, e6⟩

theorem chk6 : allC 6 0 st0 = true := by decide +kernel

/-- Five inputs do not always conflict (6 is sharp). -/
theorem chk5 : allC 5 0 st0 = false := by decide +kernel

end LibAccFull1Chk

#print axioms LibAccFull1Chk.chk6
#print axioms LibAccFull1Chk.chk5
