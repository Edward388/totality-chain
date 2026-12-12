/-
  bsd/DescentCert.lean — T39 cycle 260 (goal G12): for 29 rank-1 congruent curves E_n (801 ≤ n ≤ 1000) the found point
  is not in E[2] + 2E(Q): its 2-descent image differs from all four torsion images modulo squares.

  Lean 4 core, rfl. A point x = X/b² (X = ±a) has descent image (x, x − n) ≡ (X, X − nb²) modulo squares; the torsion
  images are (1, 1), (−1, −n), (n, 2), (−n, −2n) (TorsionImage). cert checks, for each row and each torsion image (u, v),
  that X·u or (X − nb²)·v is not a perfect square (isqrt by bisection). With the descent map a homomorphism on
  E(Q)/2E(Q) (DescentHomFull, TorsionShift) and E_n(Q)_tors = E[2] (classical), this gives rank E_n(Q) ≥ 1 without
  Nagell–Lutz. For n = 806, 957, 966 the found point is a double and its half Q is used (HalfCheck5).
-/
namespace DescentCert

/-- floor square root by bisection: lo² ≤ k < hi² is kept -/
def isqrtGo (k : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi => if hi ≤ lo + 1 then lo else
      let mid := (lo + hi) / 2
      if mid * mid ≤ k then isqrtGo k f mid hi else isqrtGo k f lo mid

def isSqN (k : Nat) : Bool := let r := isqrtGo k 256 0 (k + 1); Nat.beq (r * r) k

def isSqI : Int → Bool
  | Int.ofNat k => isSqN k
  | Int.negSucc _ => false

def rows : List (Nat × Bool × Nat × Nat) :=
  [(942, false, 3570843, 73),
   (830, true, 2790045, 29),
   (943, true, 1413721, 20),
   (813, true, 220323, 11),
   (869, true, 8383419, 49),
   (949, true, 900601, 30),
   (973, true, 38332, 3),
   (814, true, 60236, 5),
   (870, true, 21025, 2),
   (894, false, 8283750, 97),
   (951, true, 100489, 5),
   (839, true, 1719636199801, 12079),
   (871, true, 339333241, 85),
   (895, true, 714025, 22),
   (821, true, 552056430025, 6118),
   (901, true, 48841, 4),
   (934, false, 74498, 9),
   (854, true, 185150, 13),
   (902, false, 10082, 153),
   (935, true, 83521, 3),
   (959, true, 9409, 1),
   (861, true, 105861, 1),
   (885, true, 5991360, 59),
   (910, true, 4225, 2),
   (806, true, 3038, 1),
   (966, true, 11109, 1),
   (957, true, 27753, 2),
   (807, true, 122761831260084025, 11180341),
   (815, true, 38250380530932025, 1497249)]

def certRow (r : Nat × Bool × Nat × Nat) : Bool :=
  let n : Int := r.1
  let X : Int := if r.2.1 then r.2.2.1 else - (r.2.2.1 : Int)
  let b : Int := r.2.2.2
  let Y := X - n * b * b
  [((1 : Int), (1 : Int)), (-1, -n), (n, 2), (-n, -2 * n)].all (fun (u, v) => !(isSqI (X * u)) || !(isSqI (Y * v)))

theorem cert : rows.all certRow = true := rfl
theorem count : rows.length = 29 := rfl

/-- the checker discriminates: 1285² is a square, and the double P = 2Q at n = 806 (trivial image) fails -/
theorem sanity : isSqN 1651225 = true ∧ certRow (806, true, 1651225, 42) = false := ⟨rfl, rfl⟩

end DescentCert

#print axioms DescentCert.cert
#print axioms DescentCert.count
#print axioms DescentCert.sanity
