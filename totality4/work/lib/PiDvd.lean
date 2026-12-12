/-
  lib/PiDvd.lean — T46 shared library (G2368–G2371, for agent1 T48 (CM, a_{p²}) and agent2): arithmetic of
  O = ℤ[θ], θ² = θ − K, in coordinates a + bθ ↦ (a, b), with N(a, b) = a² + ab + Kb² (lib/NormCS.N).
    mulA, mulB      (x + yθ)(a + bθ) = (xa − Kyb) + (xb + ya + yb)θ
    norm_mul        N(αβ) = N(α) N(β)
    mul_conj        α · ᾱ = (N α, 0) with ᾱ = (x + y, −y)
    pi_dvd          p = N(π) prime, p ∣ N(β), p ∣ xv − yu ⇒ β = π γ   (γ = β π̄ / p, explicit)
    prime_elem      p = N(π) prime, p ∣ N(β) ⇒ π ∣ β ∨ π̄ ∣ β
    split_sq        K ≥ 2, N(β) = p² ⇒ β ∈ ±{π², p, π̄²}       (the covering half of r(p²) = 6)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormClassify

namespace LibPiDvd
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify

def mulA (K x y a b : Int) : Int := x * a - K * (y * b)
def mulB (_K x y a b : Int) : Int := x * b + y * a + y * b

theorem norm_mul (K x y a b : Int) : N K (mulA K x y a b) (mulB K x y a b) = N K x y * N K a b := by
  unfold N mulA mulB; lib_int

theorem mul_conj (K x y : Int) : mulA K x y (x + y) (-y) = N K x y ∧ mulB K x y (x + y) (-y) = 0 := by
  unfold N mulA mulB; exact ⟨by lib_int, by lib_int⟩

/-- **Division by π**: p = N(π), p ∣ N(β), p ∣ xv − yu ⇒ β = π γ. -/
theorem pi_dvd {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y u v : Int)
    (hxy : N K x y = (p : Int)) (hβ : IDv (p : Int) (N K u v)) (hc : IDv (p : Int) (x * v - y * u)) :
    ∃ n m : Int, u = mulA K x y n m ∧ v = mulB K x y n m := by
  obtain ⟨m, hm⟩ := hc
  obtain ⟨c, hcN⟩ := hβ
  -- a' = u x + u y + K v y, b' = x v − y u = p m
  have ha : IDv (p : Int) ((u * x + u * y + K * (v * y)) * (u * x + u * y + K * (v * y))) := by
    refine ⟨c * N K x y - (u * x + u * y + K * (v * y)) * m - K * ((p : Int) * (m * m)), ?_⟩
    have e : (u * x + u * y + K * (v * y)) * (u * x + u * y + K * (v * y))
        = N K u v * N K x y - (u * x + u * y + K * (v * y)) * (x * v - y * u) - K * ((x * v - y * u) * (x * v - y * u)) := by
      unfold N; lib_int
    rw [e, hcN, hm]; lib_int
  obtain ⟨n, hn⟩ := (euclid_int hP ha).elim id id
  refine ⟨n, m, ?_, ?_⟩
  · apply cancel_p h1
    have e : (p : Int) * mulA K x y n m = x * (u * x + u * y + K * (v * y)) - K * (y * (x * v - y * u)) := by
      rw [hn, hm]; unfold mulA; lib_int
    rw [e, ← hxy]; unfold N; lib_int
  · apply cancel_p h1
    have e : (p : Int) * mulB K x y n m = x * (x * v - y * u) + y * (u * x + u * y + K * (v * y)) + y * (x * v - y * u) := by
      rw [hn, hm]; unfold mulB; lib_int
    rw [e, ← hxy]; unfold N; lib_int

/-- **π is a prime element**: p = N(π) prime, p ∣ N(β) ⇒ π ∣ β or π̄ ∣ β. -/
theorem prime_elem {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y u v : Int)
    (hxy : N K x y = (p : Int)) (hβ : IDv (p : Int) (N K u v)) :
    (∃ n m : Int, u = mulA K x y n m ∧ v = mulB K x y n m) ∨
    (∃ n m : Int, u = mulA K (x + y) (-y) n m ∧ v = mulB K (x + y) (-y) n m) := by
  obtain ⟨c, hc⟩ := hβ
  have hp : IDv (p : Int) ((x * v - y * u) * ((x + y) * v - (-y) * u)) :=
    ⟨v * v - y * y * c, by rw [split_prod, hxy, hc]; lib_int⟩
  cases euclid_int hP hp with
  | inl hA => exact Or.inl (pi_dvd hP h1 K x y u v hxy ⟨c, hc⟩ hA)
  | inr hB =>
    have hcj : N K (x + y) (-y) = (p : Int) := by rw [← hxy]; unfold N; lib_int
    exact Or.inr (pi_dvd hP h1 K (x + y) (-y) u v hcj ⟨c, hc⟩ hB)

/-- the six elements of norm p² when p = ππ̄ splits: ±π², ±p, ±π̄². -/
def Six (K x y : Int) (p : Int) (u v : Int) : Prop :=
  (u = mulA K x y x y ∧ v = mulB K x y x y) ∨ (u = -mulA K x y x y ∧ v = -mulB K x y x y) ∨
  (u = p ∧ v = 0) ∨ (u = -p ∧ v = 0) ∨
  (u = mulA K (x + y) (-y) (x + y) (-y) ∧ v = mulB K (x + y) (-y) (x + y) (-y)) ∨
  (u = -mulA K (x + y) (-y) (x + y) (-y) ∧ v = -mulB K (x + y) (-y) (x + y) (-y))

/-- **Split p²**: N(β) = p² ⇒ β ∈ ±{π², p, π̄²} (K ≥ 2). -/
theorem split_sq (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (x y u v : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (huv : N ((k + 2 : Nat) : Int) u v = (p : Int) * (p : Int)) :
    Six ((k + 2 : Nat) : Int) x y (p : Int) u v := by
  have hcj : N ((k + 2 : Nat) : Int) (x + y) (-y) = (p : Int) := by rw [← hxy]; unfold N; lib_int
  have hN : ∀ (a b n m : Int), N ((k + 2 : Nat) : Int) a b = (p : Int) →
      u = mulA ((k + 2 : Nat) : Int) a b n m → v = mulB ((k + 2 : Nat) : Int) a b n m →
      N ((k + 2 : Nat) : Int) n m = (p : Int) := fun a b n m hab hu hv => by
    apply cancel_p h1
    rw [← huv, hu, hv, norm_mul, hab]
  have hpq : mulA ((k + 2 : Nat) : Int) x y (x + y) (-y) = (p : Int) ∧ mulB ((k + 2 : Nat) : Int) x y (x + y) (-y) = 0 := by
    rw [← hxy]; exact mul_conj _ x y
  have hqp : mulA ((k + 2 : Nat) : Int) (x + y) (-y) x y = (p : Int) ∧ mulB ((k + 2 : Nat) : Int) (x + y) (-y) x y = 0 := by
    rw [← hxy]; unfold N mulA mulB; exact ⟨by lib_int, by lib_int⟩
  cases prime_elem hP h1 _ x y u v hxy ⟨p, huv⟩ with
  | inl hπ =>
    obtain ⟨n, m, hu, hv⟩ := hπ
    rcases prime_rep_unique k hP h1 x y n m hxy (hN x y n m hxy hu hv) with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by rw [hu, e1, e2], by rw [hv, e1, e2]⟩
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [hu, e1, e2]; unfold mulA; lib_int
      · rw [hv, e1, e2]; unfold mulB; lib_int
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [hu, e1, e2]; exact hpq.1
      · rw [hv, e1, e2]; exact hpq.2
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · rw [hu, e1, e2, ← hpq.1]; unfold mulA; lib_int
      · rw [hv, e1, e2]; have := hpq.2; unfold mulB at this ⊢
        calc x * y + y * -(x + y) + y * y = -(x * -y + y * (x + y) + y * -y) := by lib_int
          _ = -0 := by rw [this]
          _ = 0 := rfl
  | inr hπ =>
    obtain ⟨n, m, hu, hv⟩ := hπ
    rcases prime_rep_unique k hP h1 x y n m hxy (hN (x + y) (-y) n m hcj hu hv) with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [hu, e1, e2]; exact hqp.1
      · rw [hv, e1, e2]; exact hqp.2
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · rw [hu, e1, e2, ← hqp.1]; unfold mulA; lib_int
      · rw [hv, e1, e2]; have := hqp.2; unfold mulB at this ⊢
        calc (x + y) * -y + -y * -x + -y * -y = -((x + y) * y + -y * x + -y * y) := by lib_int
          _ = -0 := by rw [this]
          _ = 0 := rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hu, e1, e2], by rw [hv, e1, e2]⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · rw [hu, e1, e2]; unfold mulA; lib_int
      · rw [hv, e1, e2]; unfold mulB; lib_int

end LibPiDvd

#print axioms LibPiDvd.norm_mul
#print axioms LibPiDvd.mul_conj
#print axioms LibPiDvd.pi_dvd
#print axioms LibPiDvd.prime_elem
#print axioms LibPiDvd.split_sq
