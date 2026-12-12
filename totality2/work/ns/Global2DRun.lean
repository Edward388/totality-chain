/-
  ns/Global2DRun.lean — T37 cycle 69: 2D global regularity of every Galerkin truncation, along a whole
  Crank–Nicolson run.

  Lean 4 core plus ns/Galerkin2DCN (Nn, neutral_enstrophy) , ns/Galerkin2D (enstrophy_zero),
  ns/Enstrophy2D (cn_weighted), ns/LerayDiscrete (tele_run). Modes 0..N−1 of a 2D truncation, any run
  a^0, a^1, … of CN steps with the nonlinearity at the midpoint:
      Z_T + Σ_{t<T} hν Σ_n |k_n|²·|k_n|²(a^{t+1}_n + a^t_n)² = Z_0,    Z_t = Σ_n |k_n|² (a^t_n)²
  so the enstrophy never exceeds its initial value and the total H²-dissipation is ≤ Z_0, for every N, T
  (no smallness, no step restriction): the discrete 2D global regularity theorem, in Lean.
-/
import ns.Galerkin2DCN
import ns.LerayDiscrete

namespace Global2DRun
open DetChain NSChain Enstrophy2D Galerkin2D Galerkin2DCN

section Ring
variable {R : Type} (K : CRing R)

def Zt (k : Nat → V2 R) (a : Nat → Nat → R) (N t : Nat) : R :=
  sumN K (fun n => K.mul (n2 K (k n)) (K.mul (a t n) (a t n))) N

def Dt (k : Nat → V2 R) (a : Nat → Nat → R) (h nu : R) (N t : Nat) : R :=
  K.mul h (K.mul nu (sumN K (fun n => K.mul (n2 K (k n)) (K.mul (n2 K (k n))
    (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n))))) N))

/-- **2D enstrophy equality along a run.** -/
theorem run_enstrophy (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (a : Nat → Nat → R) (h nu : R) (N : Nat)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r)))
    (h3 : ∀ x : R, K.add (K.add x x) x = K.zero → x = K.zero)
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n)) = K.mul h (K.add (K.neg (K.mul nu (K.mul (n2 K (k n))
      (K.add (a (t + 1) n) (a t n))))) (Nn K k δ (fun m => K.add (a (t + 1) m) (a t m)) N n))) (T : Nat) :
    K.add (Zt K k a N T) (sumN K (Dt K k a h nu N) T) = Zt K k a N 0 :=
  LerayDiscrete.tele_run K (Zt K k a N) (Dt K k a h nu N) (fun t =>
    cn_weighted K (fun n => n2 K (k n)) (a t) (a (t + 1)) (fun n => n2 K (k n))
      (Nn K k δ (fun m => K.add (a (t + 1) m) (a t m)) N) h nu N (step t)
      ((neutral_enstrophy K k δ _ N).trans (enstrophy_zero K k δ _ (lst N) hsym1 hsym2 htri h3))) T

/-- **2D global bound**: Z_T ≤ Z_0 and Σ dissipation ≤ Z_0. -/
theorem run_bound (P : Cone K) (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (a : Nat → Nat → R) (h nu : R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r)))
    (h3 : ∀ x : R, K.add (K.add x x) x = K.zero → x = K.zero)
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n)) = K.mul h (K.add (K.neg (K.mul nu (K.mul (n2 K (k n))
      (K.add (a (t + 1) n) (a t n))))) (Nn K k δ (fun m => K.add (a (t + 1) m) (a t m)) N n))) (T : Nat) :
    Le K P (Zt K k a N T) (Zt K k a N 0) ∧ Le K P (sumN K (Dt K k a h nu N) T) (Zt K k a N 0) := by
  have eq := run_enstrophy K k δ a h nu N hsym1 hsym2 htri h3 step T
  have nk : ∀ n, P.nn (n2 K (k n)) := fun n => n2_nn K P (k n)
  have hZ : P.nn (Zt K k a N T) := sumN_nn K P _ (fun n => P.nn_mul _ _ (nk n) (P.nn_sq _)) N
  have hD : P.nn (sumN K (Dt K k a h nu N) T) := sumN_nn K P _ (fun t =>
    P.nn_mul _ _ hh (P.nn_mul _ _ hnu (sumN_nn K P _ (fun n =>
      P.nn_mul _ _ (nk n) (P.nn_mul _ _ (nk n) (P.nn_sq _))) N))) T
  refine ⟨⟨_, hD, eq⟩, ⟨Zt K k a N T, hZ, ?_⟩⟩
  rw [K.add_comm]; exact eq

end Ring

end Global2DRun

#print axioms Global2DRun.run_enstrophy
#print axioms Global2DRun.run_bound
