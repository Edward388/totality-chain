/-
  lang/SCBExtBetti — SC_MAP step S4 on the exterior model (Betti numbers of an abelian variety). The number bet g k of
  basis lists of length g and degree k (digits of degrees 0, 1, 1, 2, lang/SCBExtEnc) satisfies the digit recursion
      bet (g + 1) k = bet g k + 2 bet g (k − 1) + bet g (k − 2),
  and the binomial numbers bn n k (Pascal's rule) satisfy the same recursion in steps of 2 (bn2_0, bn2_1, bn2_k), so
      bet g k = bn (2g) k                                                                          (bet_bn)
  i.e. b_k = C(2g, k), the Betti numbers of a g-dimensional abelian variety (dim Λ^k of a rank 2g module).
    bet, bn, bn_zero, r4, tg, bn2_0, bn2_1, bn2_k, bet_bn
  Lean 4 core plus lang/SCBExtDeg; proofs by structural recursion, no axioms.
-/
import lang.SCBExtDeg

namespace SCBExtBetti

open SCBExtDeg

/-- the number of basis lists of length g and degree k (digit recursion). -/
def bet : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | g + 1, 0 => bet g 0
  | g + 1, 1 => bet g 1 + (bet g 0 + bet g 0)
  | g + 1, k + 2 => bet g (k + 2) + (bet g (k + 1) + bet g (k + 1)) + bet g k

/-- binomial numbers by Pascal's rule. -/
def bn : Nat → Nat → Nat
  | 0, k => match k with
    | 0 => 1
    | _ + 1 => 0
  | n + 1, k => match k with
    | 0 => 1
    | k + 1 => bn n k + bn n (k + 1)

theorem bn_zero : ∀ n, bn n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem r4 (a b c : Nat) : (a + b) + (b + c) = (c + (b + b)) + a := by
  rw [nadd_assoc a b (b + c), ← nadd_assoc b b c, nadd_comm a ((b + b) + c), nadd_comm (b + b) c]

theorem tg (g : Nat) : (g + 1) + (g + 1) = (g + g) + 2 := congrArg (fun x => x + 1) (sadd g g)

theorem bn2_0 (n : Nat) : bn (n + 2) 0 = bn n 0 := (bn_zero n).symm

theorem bn2_1 (n : Nat) : bn (n + 2) 1 = bn n 1 + (bn n 0 + bn n 0) := by
  show 1 + (bn n 0 + bn n 1) = bn n 1 + (bn n 0 + bn n 0)
  rw [bn_zero n, ← nadd_assoc 1 1 (bn n 1), nadd_comm (1 + 1) (bn n 1)]

theorem bn2_k (n k : Nat) : bn (n + 2) (k + 2) = bn n (k + 2) + (bn n (k + 1) + bn n (k + 1)) + bn n k := by
  show (bn n k + bn n (k + 1)) + (bn n (k + 1) + bn n (k + 2)) = (bn n (k + 2) + (bn n (k + 1) + bn n (k + 1))) + bn n k
  exact r4 _ _ _

/-- **b_k = C(2g, k).** -/
theorem bet_bn : ∀ g k, bet g k = bn (g + g) k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | g + 1, 0 => (bet_bn g 0).trans (bn_zero (g + g))
  | g + 1, 1 => by
    rw [tg g, bn2_1 (g + g)]
    show bet g 1 + (bet g 0 + bet g 0) = bn (g + g) 1 + (bn (g + g) 0 + bn (g + g) 0)
    rw [bet_bn g 1, bet_bn g 0]
  | g + 1, k + 2 => by
    rw [tg g, bn2_k (g + g) k]
    show bet g (k + 2) + (bet g (k + 1) + bet g (k + 1)) + bet g k
      = bn (g + g) (k + 2) + (bn (g + g) (k + 1) + bn (g + g) (k + 1)) + bn (g + g) k
    rw [bet_bn g (k + 2), bet_bn g (k + 1), bet_bn g k]

end SCBExtBetti

#print axioms SCBExtBetti.bn_zero
#print axioms SCBExtBetti.r4
#print axioms SCBExtBetti.tg
#print axioms SCBExtBetti.bn2_0
#print axioms SCBExtBetti.bn2_1
#print axioms SCBExtBetti.bn2_k
#print axioms SCBExtBetti.bet_bn
