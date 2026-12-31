/-
  lang/SCBExtBettiSym — SC_MAP step S4d on the exterior model (Poincaré duality for Betti numbers). For the binomial
  numbers bn of lang/SCBExtBetti:
      bn n (n + k + 1) = 0,   bn n n = 1                                                           (bn_over, bn_diag)
      k + j = n  ⇒  bn n k = bn n j                                                                (bn_symm)
  and so, with b_k = bet g k = C(2g, k) (lang/SCBExtBetti),
      k + j = 2g  ⇒  b_k = b_j                                                                     (bet_symm)
  the numerical form of Poincaré duality H^k ≅ (H^(2g − k))^∨ on an abelian variety of dimension g.
    bn_over, bn_diag, bn_symm, bet_symm
  Lean 4 core plus lang/SCBExtBetti; proofs by structural recursion, no axioms.
-/
import lang.SCBExtBetti

namespace SCBExtBettiSym

open SCBExtDeg SCBExtBetti

theorem bn_over : ∀ n k, bn n (n + k + 1) = 0
  | 0, _ => rfl
  | n + 1, k => by
    show bn n ((n + 1) + k) + bn n (((n + 1) + k) + 1) = 0
    rw [sadd n k]
    have h2 : bn n (((n + k) + 1) + 1) = 0 := bn_over n (k + 1)
    rw [bn_over n k, h2]

theorem bn_diag : ∀ n, bn n n = 1
  | 0 => rfl
  | n + 1 => by
    have h : bn n (n + 1) = 0 := bn_over n 0
    show bn n n + bn n (n + 1) = 1
    exact (congrArg (· + bn n (n + 1)) (bn_diag n)).trans (congrArg (1 + ·) h)

/-- **C(n, k) = C(n, n − k).** -/
theorem bn_symm : ∀ n k j, k + j = n → bn n k = bn n j
  | 0, 0, 0, _ => rfl
  | 0, 0, _ + 1, h => Nat.noConfusion h
  | 0, k + 1, j, h => Nat.noConfusion ((sadd k j).symm.trans h)
  | n + 1, 0, j, h => by
    have hj : j = n + 1 := (zadd j).symm.trans h
    rw [hj]
    exact (bn_diag (n + 1)).symm
  | n + 1, k + 1, 0, h => by
    have hk : k + 1 = n + 1 := h
    rw [hk]
    exact bn_diag (n + 1)
  | n + 1, k + 1, j + 1, h => by
    have h' : (k + 1) + j = n := Nat.succ.inj h
    have h1 : k + (j + 1) = n := (sadd k j).symm.trans h'
    show bn n k + bn n (k + 1) = bn n j + bn n (j + 1)
    rw [bn_symm n k (j + 1) h1, bn_symm n (k + 1) j h', nadd_comm]

/-- **b_k = b_(2g − k).** -/
theorem bet_symm (g k j : Nat) (h : k + j = g + g) : bet g k = bet g j := by
  rw [bet_bn g k, bet_bn g j]
  exact bn_symm (g + g) k j h

end SCBExtBettiSym

#print axioms SCBExtBettiSym.bn_over
#print axioms SCBExtBettiSym.bn_diag
#print axioms SCBExtBettiSym.bn_symm
#print axioms SCBExtBettiSym.bet_symm
