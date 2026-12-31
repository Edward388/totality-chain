/-
  lang/SCBExtEuler — SC_MAP step S4 on the exterior model (Euler characteristic). With the binomial numbers bn of
  lang/SCBExtBetti, the even and odd partial sums ev n m = Σ_(j<m) bn n (2j), od n m = Σ_(j<m) bn n (2j + 1) satisfy
      od (n + 1) m = sm n (2m),   ev (n + 1) (m + 1) = sm n (2m + 1)                                (od_sm, ev_sm)
      od (n + 1) (n + 1) = ev (n + 1) (n + 1) = 2^n                                               (od_total, ev_total)
  so for an abelian variety of dimension g ≥ 1 (n + 1 = 2g) the even and odd Betti numbers both add up to 2^(2g − 1)
  and the Euler characteristic Σ (−1)^k b_k is 0 (euler).
    od_sm, ev_sm, sm_stable, od_total, ev_total, euler
  Lean 4 core plus lang/SCBExtBettiTot; proofs by structural recursion, no axioms.
-/
import lang.SCBExtBettiTot

namespace SCBExtEuler

open SCBExtDeg SCBExtBetti SCBExtBettiSym SCBExtBettiTot

/-- Odd partial sums bn n 1 + bn n 3 + … (m terms). -/
def od (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => od n m + bn n (m + m + 1)

/-- Even partial sums bn n 0 + bn n 2 + … (m terms). -/
def ev (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => ev n m + bn n (m + m)

theorem od_sm (n : Nat) : ∀ m, od (n + 1) m = sm n (m + m)
  | 0 => rfl
  | m + 1 => by
    show od (n + 1) m + (bn n (m + m) + bn n (m + m + 1)) = sm n ((m + 1) + m) + bn n ((m + 1) + m)
    rw [od_sm n m, sadd m m]
    exact (nadd_assoc (sm n (m + m)) (bn n (m + m)) (bn n (m + m + 1))).symm

theorem ev_sm (n : Nat) : ∀ m, ev (n + 1) (m + 1) = sm n (m + m + 1)
  | 0 => congrArg (0 + ·) (bn_zero n).symm
  | m + 1 => by
    show ev (n + 1) (m + 1) + (bn n ((m + 1) + m) + bn n ((m + 1) + m + 1))
      = (sm n ((m + 1) + m) + bn n ((m + 1) + m)) + bn n ((m + 1) + m + 1)
    rw [ev_sm n m, sadd m m]
    exact (nadd_assoc (sm n (m + m + 1)) (bn n (m + m + 1)) (bn n (m + m + 1 + 1))).symm

/-- **The partial sums stop growing after n.** -/
theorem sm_stable (n : Nat) : ∀ j, sm n (n + 1 + j) = sm n (n + 1)
  | 0 => rfl
  | j + 1 => by
    show sm n (n + 1 + j) + bn n (n + 1 + j) = sm n (n + 1)
    have h : bn n (n + 1 + j) = 0 := (congrArg (bn n) (sadd n j)).trans (bn_over n j)
    rw [sm_stable n j, h]
    rfl

/-- **Σ_odd C(n + 1, k) = 2^n.** -/
theorem od_total (n : Nat) : od (n + 1) (n + 1) = p2 n :=
  (od_sm n (n + 1)).trans ((sm_stable n (n + 1)).trans (tot n))

/-- **Σ_even C(n + 1, k) = 2^n.** -/
theorem ev_total (n : Nat) : ev (n + 1) (n + 1) = p2 n :=
  (ev_sm n n).trans ((congrArg (sm n) (sadd n n)).symm.trans ((sm_stable n n).trans (tot n)))

/-- **Euler characteristic 0: Σ_even b_k = Σ_odd b_k.** -/
theorem euler (n : Nat) : ev (n + 1) (n + 1) = od (n + 1) (n + 1) :=
  (ev_total n).trans (od_total n).symm

end SCBExtEuler

#print axioms SCBExtEuler.od_sm
#print axioms SCBExtEuler.ev_sm
#print axioms SCBExtEuler.sm_stable
#print axioms SCBExtEuler.od_total
#print axioms SCBExtEuler.ev_total
#print axioms SCBExtEuler.euler
