/-
  lib/NormClassify.lean — T46 shared library (G2362–G2365, for agent1 T48 (CM forms, aₚ) and agent2):
  representation counts of p, p² by N(x, y) = x² + xy + Ky² (K ≥ 2) according to the splitting of p.
    inert_sq       −(4K − 1) not a square mod p, N(x, y) = p² ⇒ (x, y) = (±p, 0)             (r(p²) = 2)
    ram_rep        d = 4K − 1 prime, N(x, y) = d ⇒ (x, y) = ±(−1, 2)                          (r(d) = 2)
    classify       class number one, p odd prime, p ∤ d: −d square mod p ⇒ a representation exists, every
                   representation is one of ±(x, y), ±(x + y, −y), and these four are distinct;
                   −d not a square ⇒ no representation
    sq_norm, sq_trace   π = x + yθ (θ² = θ − K): π² = (x² − Ky²) + (2xy + y²)θ, N(π²) = N(π)², tr π² = (tr π)² − 2N(π)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimeRepCount
import lib.InertDvd
import lib.UnitGen

namespace LibNormClassify
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibPrimeRepCount LibSqrtOfRep LibInertDvd LibRepRed LibRepClassOne

theorem cancel_p {p : Nat} (h1 : 1 < p) {a b : Int} (h : (p : Int) * a = (p : Int) * b) : a = b := by
  have hp0 : (p : Int) ≠ 0 := fun h0 => by
    have : p = 0 := Int.ofNat.inj h0
    rw [this] at h1; exact absurd h1 (by decide)
  have e2 : (p : Int) * (a - b) = 0 := by
    have : (p : Int) * (a - b) = (p : Int) * a - (p : Int) * b := by lib_int
    rw [this, h]; lib_int
  cases int_mul_zero e2 with
  | inl h' => exact absurd h' hp0
  | inr h' =>
    calc a = (a - b) + b := by lib_int
      _ = 0 + b := by rw [h']
      _ = b := by lib_int

/-- **Inert p²**: N(x, y) = p² ⇒ (x, y) = (±p, 0). -/
theorem inert_sq (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (x y : Int)
    (hno : ¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((k + 2 : Nat) : Int) - 1)))
    (h : N ((k + 2 : Nat) : Int) x y = (p : Int) * (p : Int)) :
    (x = (p : Int) ∧ y = 0) ∨ (x = -(p : Int) ∧ y = 0) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_dvd hP h1 _ x y hno ⟨p, h⟩
  have e : (p : Int) * ((p : Int) * N ((k + 2 : Nat) : Int) a b) = (p : Int) * ((p : Int) * 1) := by
    have e1 : (p : Int) * ((p : Int) * N ((k + 2 : Nat) : Int) a b) = N ((k + 2 : Nat) : Int) x y := by
      rw [ha, hb]; unfold N; lib_int
    rw [e1, h]; lib_int
  have hn : N ((k + 2 : Nat) : Int) a b = 1 := cancel_p h1 (cancel_p h1 e)
  obtain ⟨hb0, ha1⟩ := LibUnitGen.unit_gen k a b hn
  have hy : y = 0 := by rw [hb, hb0]; lib_int
  cases ha1 with
  | inl e1 => exact Or.inl ⟨by rw [ha, e1]; lib_int, hy⟩
  | inr e1 => exact Or.inr ⟨by rw [ha, e1]; lib_int, hy⟩

/-- **Ramified d = 4K − 1 prime**: N(x, y) = d ⇒ (x, y) = ±(−1, 2). -/
theorem ram_rep (k : Nat) (hP : ∀ d, d ∣ 4 * k + 7 → d = 1 ∨ d = 4 * k + 7) (x y : Int)
    (h : N ((k + 2 : Nat) : Int) x y = ((4 * k + 7 : Nat) : Int)) :
    (x = -1 ∧ y = 2) ∨ (x = 1 ∧ y = -2) := by
  have h1 : 1 < 4 * k + 7 := Nat.lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_add_left 7 (4 * k))
  have h0 : N ((k + 2 : Nat) : Int) (-1) 2 = ((4 * k + 7 : Nat) : Int) := by
    unfold N; show (-1) * (-1) + (-1) * 2 + ((k : Int) + 2) * (2 * 2) = 4 * (k : Int) + 7; lib_int
  rcases prime_rep_unique k hP h1 (-1) 2 x y h0 h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨by rw [hx]; lib_int, by rw [hy] <;> lib_int⟩
  · exact Or.inr ⟨by rw [hx]; lib_int, by rw [hy] <;> lib_int⟩
  · exact Or.inl ⟨by rw [hx]; lib_int, hy⟩

/-- the four representations ±(x, y), ±(x + y, −y). -/
def Four (x y u v : Int) : Prop :=
  (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) ∨ (u = x + y ∧ v = -y) ∨ (u = -(x + y) ∧ v = y)

/-- **Classification for class number one** (K = k + 2). -/
theorem classify {k : Nat} (hOne : LibRepClassOne.One (k + 1)) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p)
    (h2 : p ≠ 2) (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) :
    ((∃ s : Int, IDv (p : Int) (s * s + (4 * ((k + 2 : Nat) : Int) - 1))) →
      ∃ x y : Int, N ((k + 2 : Nat) : Int) x y = (p : Int) ∧
        (∀ u v : Int, N ((k + 2 : Nat) : Int) u v = (p : Int) → Four x y u v) ∧
        ¬ (x = -x ∧ y = -y) ∧ ¬ (x = x + y ∧ y = -y) ∧ ¬ (x = -(x + y) ∧ y = y) ∧
        ¬ (-x = x + y ∧ -y = -y) ∧ ¬ (-x = -(x + y) ∧ -y = y) ∧ ¬ (x + y = -(x + y) ∧ -y = y)) ∧
    ((¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((k + 2 : Nat) : Int) - 1))) →
      ∀ x y : Int, N ((k + 2 : Nat) : Int) x y ≠ (p : Int)) := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun hno x y hxy => hno (sqrt_of_rep hP h1 _ x y hxy)⟩
  obtain ⟨x, y, hxy⟩ := LibRootFromSqrt.rep_of_sqrt hOne hP h1 h2 s hs
  have hN : N ((k + 2 : Nat) : Int) x y = (p : Int) := (f_eq (k + 1) x y).symm.trans hxy
  exact ⟨x, y, hN, fun u v huv => prime_rep_unique k hP h1 x y u v hN huv, four_distinct hP h1 _ x y hd hN⟩

/-- **π²**: N(x² − Ky², 2xy + y²) = N(x, y)². -/
theorem sq_norm (K x y : Int) : N K (x * x - K * (y * y)) (2 * x * y + y * y) = N K x y * N K x y := by
  unfold N; lib_int

/-- **tr π² = (tr π)² − 2 N(π)** with tr(a + bθ) = 2a + b. -/
theorem sq_trace (K x y : Int) :
    2 * (x * x - K * (y * y)) + (2 * x * y + y * y) = (2 * x + y) * (2 * x + y) - 2 * N K x y := by
  unfold N; lib_int

end LibNormClassify

#print axioms LibNormClassify.cancel_p
#print axioms LibNormClassify.inert_sq
#print axioms LibNormClassify.ram_rep
#print axioms LibNormClassify.classify
#print axioms LibNormClassify.sq_norm
#print axioms LibNormClassify.sq_trace
