/-
  lib/PowCover.lean — T46 shared library (G2374, G2375, for agent1 T48 (CM forms: a_{pᵏ}) and agent2):
  elements of O = ℤ[θ] (θ² = θ − K) as pairs, powers, and the elements of norm pᵏ for p = N(π) prime.
    mul, neg, cj, pw, powI   product, negation, conjugation (a, b) ↦ (a + b, −b), powers πⁿ, integer powers
    mul_assoc, mul_comm, mul_one, mul_neg   ring laws used below
    norm_mul', norm_pw       N(αβ) = N α N β,  N(πⁿ) = (N π)ⁿ
    cover                    K ≥ 2, p = N(π) prime, N(β) = pⁿ ⇒ β = ± πⁱ π̄ʲ with i + j = n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PiDvd

namespace LibPowCover
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify LibPiDvd

def mul (K : Int) (a b : Int × Int) : Int × Int := (mulA K a.1 a.2 b.1 b.2, mulB K a.1 a.2 b.1 b.2)
def neg (a : Int × Int) : Int × Int := (-a.1, -a.2)
def cj (a : Int × Int) : Int × Int := (a.1 + a.2, -a.2)
def pw (K : Int) (a : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => mul K a (pw K a n)
def powI (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => z * powI z n
def Nm (K : Int) (a : Int × Int) : Int := N K a.1 a.2

theorem pair_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : ((a, b) : Int × Int) = (c, d) := by rw [h1, h2]

theorem mul_assoc (K : Int) : ∀ a b c : Int × Int, mul K a (mul K b c) = mul K (mul K a b) c
  | (a1, a2), (b1, b2), (c1, c2) => pair_eq (by dsimp only [mul]; unfold mulA mulB; lib_int) (by dsimp only [mul]; unfold mulA mulB; lib_int)

theorem mul_comm (K : Int) : ∀ a b : Int × Int, mul K a b = mul K b a
  | (a1, a2), (b1, b2) => pair_eq (by dsimp only [mul]; unfold mulA; lib_int) (by dsimp only [mul]; unfold mulB; lib_int)

theorem mul_one (K : Int) : ∀ a : Int × Int, mul K a (1, 0) = a
  | (a1, a2) => pair_eq (by dsimp only [mul]; unfold mulA; lib_int) (by dsimp only [mul]; unfold mulB; lib_int)

theorem mul_neg (K : Int) : ∀ a b : Int × Int, mul K a (neg b) = neg (mul K a b)
  | (a1, a2), (b1, b2) => pair_eq (by dsimp only [mul, neg]; unfold mulA; lib_int) (by dsimp only [mul, neg]; unfold mulB; lib_int)

theorem norm_mul' (K : Int) : ∀ a b : Int × Int, Nm K (mul K a b) = Nm K a * Nm K b
  | (a1, a2), (b1, b2) => norm_mul K a1 a2 b1 b2

theorem norm_pw (K : Int) (a : Int × Int) : ∀ n, Nm K (pw K a n) = powI (Nm K a) n
  | 0 => by show N K 1 0 = 1; unfold N; lib_int
  | n + 1 => by
    show Nm K (mul K a (pw K a n)) = Nm K a * powI (Nm K a) n
    rw [norm_mul', norm_pw K a n]

/-- ± πⁱ π̄ʲ -/
def PM (K : Int) (π : Int × Int) (n : Nat) (β : Int × Int) : Prop :=
  ∃ i j : Nat, i + j = n ∧ (β = mul K (pw K π i) (pw K (cj π) j) ∨ β = neg (mul K (pw K π i) (pw K (cj π) j)))

/-- left multiplication by π or π̄ moves ± πⁱ π̄ʲ up one step. -/
theorem pm_step_pi (K : Int) (π : Int × Int) (n : Nat) (γ : Int × Int) (h : PM K π n γ) : PM K π (n + 1) (mul K π γ) := by
  obtain ⟨i, j, hij, hγ⟩ := h
  refine ⟨i + 1, j, by rw [← hij]; lib_nat, ?_⟩
  have e : mul K π (mul K (pw K π i) (pw K (cj π) j)) = mul K (pw K π (i + 1)) (pw K (cj π) j) := by
    rw [mul_assoc]; rfl
  cases hγ with
  | inl h => exact Or.inl (by rw [h, e])
  | inr h => exact Or.inr (by rw [h, mul_neg, e])

theorem pm_step_cj (K : Int) (π : Int × Int) (n : Nat) (γ : Int × Int) (h : PM K π n γ) : PM K π (n + 1) (mul K (cj π) γ) := by
  obtain ⟨i, j, hij, hγ⟩ := h
  refine ⟨i, j + 1, by rw [← hij]; lib_nat, ?_⟩
  have e : mul K (cj π) (mul K (pw K π i) (pw K (cj π) j)) = mul K (pw K π i) (pw K (cj π) (j + 1)) := by
    rw [mul_assoc, mul_comm K (cj π) (pw K π i), ← mul_assoc]; rfl
  cases hγ with
  | inl h => exact Or.inl (by rw [h, e])
  | inr h => exact Or.inr (by rw [h, mul_neg, e])

/-- **Elements of norm pⁿ**: K ≥ 2, p = N(π) prime, N(β) = pⁿ ⇒ β = ± πⁱ π̄ʲ (i + j = n). -/
theorem cover (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (π : Int × Int)
    (hπ : Nm ((k + 2 : Nat) : Int) π = (p : Int)) :
    ∀ (n : Nat) (β : Int × Int), Nm ((k + 2 : Nat) : Int) β = powI (p : Int) n → PM ((k + 2 : Nat) : Int) π n β
  | 0, (u, v), h => by
    obtain ⟨hv, hu⟩ := LibUnitGen.unit_gen k u v h
    have e0 : mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) π 0) (pw ((k + 2 : Nat) : Int) (cj π) 0) = (1, 0) :=
      mul_one _ (1, 0)
    refine ⟨0, 0, rfl, ?_⟩
    rw [e0]
    cases hu with
    | inl h' => exact Or.inl (by rw [h', hv])
    | inr h' => exact Or.inr (by rw [h', hv]; show ((-1, 0) : Int × Int) = (-1, -0); exact pair_eq rfl (by lib_int))
  | n + 1, (u, v), h => by
    obtain ⟨x, y⟩ := π
    have hxy : N ((k + 2 : Nat) : Int) x y = (p : Int) := hπ
    have hβ : IDv (p : Int) (N ((k + 2 : Nat) : Int) u v) := ⟨powI (p : Int) n, h⟩
    have hγ : ∀ n' m' : Int, N ((k + 2 : Nat) : Int) u v = N ((k + 2 : Nat) : Int) x y * N ((k + 2 : Nat) : Int) n' m' →
        Nm ((k + 2 : Nat) : Int) (n', m') = powI (p : Int) n := fun n' m' e => by
      apply cancel_p h1
      calc (p : Int) * N ((k + 2 : Nat) : Int) n' m' = N ((k + 2 : Nat) : Int) x y * N ((k + 2 : Nat) : Int) n' m' := by rw [hxy]
        _ = N ((k + 2 : Nat) : Int) u v := e.symm
        _ = (p : Int) * powI (p : Int) n := h
    cases prime_elem hP h1 _ x y u v hxy hβ with
    | inl hd =>
      obtain ⟨n', m', hu, hv⟩ := hd
      have eβ : ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) (x, y) (n', m') := pair_eq hu hv
      have hn := hγ n' m' (by rw [hu, hv]; exact norm_mul _ x y n' m')
      rw [eβ]
      exact pm_step_pi _ (x, y) n (n', m') (cover k hP h1 (x, y) hπ n (n', m') hn)
    | inr hd =>
      obtain ⟨n', m', hu, hv⟩ := hd
      have eβ : ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) (cj (x, y)) (n', m') := pair_eq hu hv
      have hcj : N ((k + 2 : Nat) : Int) (x + y) (-y) = N ((k + 2 : Nat) : Int) x y := by unfold N; lib_int
      have hn := hγ n' m' (by rw [hu, hv, ← hcj]; exact norm_mul _ (x + y) (-y) n' m')
      rw [eβ]
      exact pm_step_cj _ (x, y) n (n', m') (cover k hP h1 (x, y) hπ n (n', m') hn)

end LibPowCover

#print axioms LibPowCover.mul_assoc
#print axioms LibPowCover.mul_comm
#print axioms LibPowCover.mul_one
#print axioms LibPowCover.mul_neg
#print axioms LibPowCover.norm_mul'
#print axioms LibPowCover.norm_pw
#print axioms LibPowCover.pm_step_pi
#print axioms LibPowCover.pm_step_cj
#print axioms LibPowCover.cover

#print axioms LibPowCover.pair_eq
