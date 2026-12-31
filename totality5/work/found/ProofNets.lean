/-
  T179. found/ProofNets — proof nets as a point (multiplicative linear
  logic, MLL, the linear coordinate T68): formulas, involutive linear
  negation, one-sided sequent derivations (ax, ⊗, ⅋, exchange).
  * The proof-net count invariant (Euler characteristic of a correct net):
    for every derivable ⊢ Γ,  #atoms(Γ) = 2·(#⊗(Γ) + 1), i.e. a net with
    k axiom links has exactly k − 1 tensors — the numerical shadow of the
    Danos–Regnier criterion (switching graphs are trees).
  Full sequentialization, deep inference and the geometry of interaction
  are cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace PN

inductive F where
  | pos : Nat → F
  | neg : Nat → F
  | tensor : F → F → F
  | par : F → F → F

def dual : F → F
  | .pos n => .neg n
  | .neg n => .pos n
  | .tensor a b => .par (dual a) (dual b)
  | .par a b => .tensor (dual a) (dual b)

theorem dual_dual : (a : F) → dual (dual a) = a
  | .pos _ => rfl
  | .neg _ => rfl
  | .tensor a b => by show F.tensor (dual (dual a)) (dual (dual b)) = _; rw [dual_dual a, dual_dual b]
  | .par a b => by show F.par (dual (dual a)) (dual (dual b)) = _; rw [dual_dual a, dual_dual b]

def atc : F → Nat
  | .pos _ => 1
  | .neg _ => 1
  | .tensor a b => atc a + atc b
  | .par a b => atc a + atc b

def tc : F → Nat
  | .pos _ => 0
  | .neg _ => 0
  | .tensor a b => tc a + tc b + 1
  | .par a b => tc a + tc b

def sumL (m : F → Nat) : List F → Nat
  | [] => 0
  | a :: l => m a + sumL m l

theorem sumL_app (m : F → Nat) : (l k : List F) → sumL m (l ++ k) = sumL m l + sumL m k
  | [], k => (Nat.zero_add _).symm
  | a :: l, k => by
    show m a + sumL m (l ++ k) = m a + sumL m l + sumL m k
    rw [sumL_app m l k, Nat.add_assoc]

inductive D : List F → Type where
  | ax (n : Nat) : D [.pos n, .neg n]
  | tensor {Γ Δ : List F} {a b : F} : D (Γ ++ [a]) → D (Δ ++ [b]) → D (Γ ++ Δ ++ [.tensor a b])
  | par {Γ : List F} {a b : F} : D (Γ ++ [a, b]) → D (Γ ++ [.par a b])
  | exch {Γ Δ : List F} {a b : F} : D (Γ ++ [a, b] ++ Δ) → D (Γ ++ [b, a] ++ Δ)

theorem dbl (X : Nat) : (Y : Nat) → X + X + 1 + 1 + (Y + Y + 1 + 1) = X + Y + 1 + (X + Y + 1) + 1 + 1
  | 0 => by
    show X + X + 1 + 1 + 1 + 1 = X + 1 + X + 1 + 1 + 1
    rw [Nat.add_right_comm X 1 X]
  | Y + 1 => by
    show X + X + 1 + 1 + (Y + 1 + Y + 1 + 1 + 1) = X + Y + 1 + 1 + (X + Y + 1) + 1 + 1 + 1
    rw [Nat.add_right_comm Y 1 Y, Nat.add_right_comm (X + Y + 1) 1 (X + Y + 1)]
    show X + X + 1 + 1 + (Y + Y + 1 + 1) + 1 + 1 = X + Y + 1 + (X + Y + 1) + 1 + 1 + 1 + 1
    rw [dbl X Y]

theorem ten_arith (g d A B tg td TA TB : Nat)
    (h1 : g + A = tg + TA + (tg + TA) + 1 + 1) (h2 : d + B = td + TB + (td + TB) + 1 + 1) :
    g + d + (A + B) = tg + td + (TA + TB + 1) + (tg + td + (TA + TB + 1)) + 1 + 1 := by
  rw [Nat.add_add_add_comm g d A B, h1, h2]
  show _ = tg + td + (TA + TB) + 1 + (tg + td + (TA + TB) + 1) + 1 + 1
  rw [Nat.add_add_add_comm tg td TA TB]
  exact dbl _ _

theorem sumL_swap (m : F → Nat) (Γ Δ : List F) (a b : F) :
    sumL m (Γ ++ [a, b] ++ Δ) = sumL m (Γ ++ [b, a] ++ Δ) := by
  rw [sumL_app, sumL_app, sumL_app, sumL_app]
  show sumL m Γ + (m a + (m b + 0)) + sumL m Δ = sumL m Γ + (m b + (m a + 0)) + sumL m Δ
  rw [Nat.add_zero, Nat.add_zero, Nat.add_comm (m a)]

/-- Euler-characteristic invariant of MLL proofs: atoms = 2·(tensors + 1) -/
theorem euler {Γ : List F} (d : D Γ) : sumL atc Γ = sumL tc Γ + sumL tc Γ + 1 + 1 := by
  induction d with
  | ax _ => rfl
  | @tensor Γ Δ a b _ _ ih1 ih2 =>
    rw [sumL_app, sumL_app] at ih1 ih2
    rw [sumL_app, sumL_app, sumL_app, sumL_app]
    show sumL atc Γ + sumL atc Δ + (atc a + atc b + 0) =
      sumL tc Γ + sumL tc Δ + (tc a + tc b + 1 + 0) + (sumL tc Γ + sumL tc Δ + (tc a + tc b + 1 + 0)) + 1 + 1
    have h1 : sumL atc Γ + (atc a + 0) = _ := ih1
    have h2 : sumL atc Δ + (atc b + 0) = _ := ih2
    rw [Nat.add_zero] at h1 h2 ⊢
    rw [Nat.add_zero]
    exact ten_arith _ _ _ _ _ _ _ _ h1 h2
  | @par Γ a b _ ih =>
    rw [sumL_app, sumL_app] at ih
    rw [sumL_app, sumL_app]
    show sumL atc Γ + (atc a + atc b + 0) = sumL tc Γ + (tc a + tc b + 0) + (sumL tc Γ + (tc a + tc b + 0)) + 1 + 1
    have h : sumL atc Γ + (atc a + (atc b + 0)) = sumL tc Γ + (tc a + (tc b + 0)) + (sumL tc Γ + (tc a + (tc b + 0))) + 1 + 1 := ih
    rw [Nat.add_zero] at h ⊢
    exact h
  | @exch Γ Δ a b _ ih =>
    rw [sumL_swap atc Γ Δ b a, sumL_swap tc Γ Δ b a]
    exact ih

end PN

end Found

#print axioms Found.PN.dual_dual
#print axioms Found.PN.dbl
#print axioms Found.PN.ten_arith
#print axioms Found.PN.sumL_swap
#print axioms Found.PN.euler
#print axioms Found.PN.sumL_app
