/-
  lang/SCBExtBettiTot — SC_MAP step S4 on the exterior model (total dimension). With the binomial numbers bn of
  lang/SCBExtBetti and the partial sums sm n m = bn n 0 + … + bn n (m − 1):
      sm (n + 1) (m + 1) = sm n m + sm n (m + 1)                                                    (pasc_sum)
      bn n 0 + … + bn n n = 2^n                                                                    (tot)
  and so, for the Betti numbers b_k = bet g k = C(2g, k) of an abelian variety of dimension g,
      b_0 + b_1 + … + b_(2g) = 2^(2g) = 4^g                                                         (bet_total, p2_four)
  the dimension of the exterior algebra on H^1, i.e. of H^*(A).
    swap4, pasc_sum, tot, smb_sm, bet_total, p2_four
  Lean 4 core plus lang/SCBExtBettiSym; proofs by structural recursion, no axioms.
-/
import lang.SCBExtBettiSym

namespace SCBExtBettiTot

open SCBExtDeg SCBExtBetti SCBExtBettiSym

/-- Partial sums bn n 0 + … + bn n (m − 1). -/
def sm (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sm n m + bn n m

/-- 2^n by recursion. -/
def p2 : Nat → Nat
  | 0 => 1
  | n + 1 => p2 n + p2 n

/-- 4^g by recursion. -/
def p4 : Nat → Nat
  | 0 => 1
  | g + 1 => (p4 g + p4 g) + (p4 g + p4 g)

theorem swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [nadd_assoc a b (c + d), ← nadd_assoc b c d, nadd_comm b c, nadd_assoc c b d, ← nadd_assoc a c (b + d)]

/-- **Pascal for partial sums.** -/
theorem pasc_sum (n : Nat) : ∀ m, sm (n + 1) (m + 1) = sm n m + sm n (m + 1)
  | 0 => by
    show 0 + bn (n + 1) 0 = 0 + (0 + bn n 0)
    rw [bn_zero n]
    rfl
  | m + 1 => by
    show sm (n + 1) (m + 1) + (bn n m + bn n (m + 1)) = (sm n m + bn n m) + (sm n (m + 1) + bn n (m + 1))
    rw [pasc_sum n m]
    exact swap4 (sm n m) (sm n (m + 1)) (bn n m) (bn n (m + 1))

/-- **The row sum of the binomial numbers is 2^n.** -/
theorem tot : ∀ n, sm n (n + 1) = p2 n
  | 0 => rfl
  | n + 1 => by
    rw [pasc_sum n (n + 1)]
    have h : bn n (n + 1) = 0 := bn_over n 0
    show sm n (n + 1) + (sm n (n + 1) + bn n (n + 1)) = p2 n + p2 n
    rw [h, tot n]
    rfl

/-- Partial sums of the Betti numbers. -/
def smb (g : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => smb g m + bet g m

theorem smb_sm (g : Nat) : ∀ m, smb g m = sm (g + g) m
  | 0 => rfl
  | m + 1 => by
    show smb g m + bet g m = sm (g + g) m + bn (g + g) m
    rw [smb_sm g m, bet_bn g m]

/-- **b_0 + … + b_(2g) = 2^(2g).** -/
theorem bet_total (g : Nat) : smb g (g + g + 1) = p2 (g + g) :=
  (smb_sm g (g + g + 1)).trans (tot (g + g))

/-- **2^(2g) = 4^g.** -/
theorem p2_four : ∀ g, p2 (g + g) = p4 g
  | 0 => rfl
  | g + 1 => by
    show p2 ((g + 1) + g) + p2 ((g + 1) + g) = (p4 g + p4 g) + (p4 g + p4 g)
    rw [sadd g g]
    show (p2 (g + g) + p2 (g + g)) + (p2 (g + g) + p2 (g + g)) = (p4 g + p4 g) + (p4 g + p4 g)
    rw [p2_four g]

end SCBExtBettiTot

#print axioms SCBExtBettiTot.swap4
#print axioms SCBExtBettiTot.pasc_sum
#print axioms SCBExtBettiTot.tot
#print axioms SCBExtBettiTot.smb_sm
#print axioms SCBExtBettiTot.bet_total
#print axioms SCBExtBettiTot.p2_four
