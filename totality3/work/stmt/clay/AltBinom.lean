/-
  stmt/clay/AltBinom — T45C-b3 combinatorial core: the signed binomial row r_k = ((-1)^i C(k, i))_{i ≤ k}, built
  by the Pascal rule r_{k+1} = (r_k, 0) - (0, r_k), sums to 0 for every k ≥ 1 (the coefficient identity behind
  cos^2 + sin^2 = 1 for exp(tX), X^2 = -delta I).  Lean 4 core only, no axioms.
-/
import lib.IntRing

namespace Open.YangMillsC.AltBinom

/-- entrywise sum of two lists (the longer tail kept) -/
def zadd : List Int → List Int → List Int
  | [], b => b
  | a :: r, [] => a :: r
  | a :: r, b :: s => (a + b) :: zadd r s

def lsum : List Int → Int
  | [] => 0
  | a :: r => a + lsum r

def lneg : List Int → List Int
  | [] => []
  | a :: r => (-a) :: lneg r

/-- the signed binomial rows -/
def row : Nat → List Int
  | 0 => [1]
  | k + 1 => zadd (row k ++ [0]) (0 :: lneg (row k))

theorem lsum_zadd : ∀ a b : List Int, lsum (zadd a b) = lsum a + lsum b
  | [], b => by show lsum b = 0 + lsum b; lib_int
  | a :: r, [] => by show a + lsum r = (a + lsum r) + 0; lib_int
  | a :: r, b :: s => by
    show (a + b) + lsum (zadd r s) = (a + lsum r) + (b + lsum s)
    rw [lsum_zadd r s]; lib_int

theorem lsum_append0 : ∀ a : List Int, lsum (a ++ [0]) = lsum a
  | [] => rfl
  | a :: r => by show a + lsum (r ++ [0]) = a + lsum r; rw [lsum_append0 r]

theorem lsum_lneg : ∀ a : List Int, lsum (lneg a) = -lsum a
  | [] => rfl
  | a :: r => by show (-a) + lsum (lneg r) = -(a + lsum r); rw [lsum_lneg r]; lib_int

/-- **the alternating binomial sum vanishes**: sum_i (-1)^i C(k+1, i) = 0 -/
theorem row_sum (k : Nat) : lsum (row (k + 1)) = 0 := by
  show lsum (zadd (row k ++ [0]) (0 :: lneg (row k))) = 0
  rw [lsum_zadd, lsum_append0]
  show lsum (row k) + (0 + lsum (lneg (row k))) = 0
  rw [lsum_lneg]; generalize lsum (row k) = s; lib_int

end Open.YangMillsC.AltBinom

#print axioms Open.YangMillsC.AltBinom.lsum_zadd
#print axioms Open.YangMillsC.AltBinom.lsum_append0
#print axioms Open.YangMillsC.AltBinom.lsum_lneg
#print axioms Open.YangMillsC.AltBinom.row_sum
