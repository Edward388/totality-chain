/-
  lib/acc/AccMixPair.lean — T46 shared library, P vs NP cell 5' (round 786). **Gates with the same large coefficients
  have the same pair coefficients.** If h and h' (period 6) have the same second difference D1^2 h = D1^2 h' (so, by
  AccMixPow / AccMixW, the same coefficients on all sets with N >= 2), then for all weights w1, w2 the pair coefficients
  agree: Dw w1 (Dw w2 h) v = Dw w1 (Dw w2 h') v (pair_eq). The reason: f = h xor h' has Dw 2 f = 0, so f has period 2,
  and every second difference of a period-2 function vanishes (D2_per2). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixWindow
namespace LibAccMixPair
set_option autoImplicit false
open LibAccMixDiff (Dw Dpow Dw_congr)
open LibAccMixPow (Dw2_pow)

def xf (h h' : Nat → Bool) : Nat → Bool := fun v => xor (h v) (h' v)

theorem Dw_xf (w : Nat) (h h' : Nat → Bool) (v : Nat) : Dw w (xf h h') v = xor (Dw w h v) (Dw w h' v) := by
  show xor (xor (h v) (h' v)) (xor (h (v + w)) (h' (v + w))) = xor (xor (h v) (h (v + w))) (xor (h' v) (h' (v + w)))
  cases h v <;> cases h' v <;> cases h (v + w) <;> cases h' (v + w) <;> rfl

theorem per2_of (f : Nat → Bool) (h : ∀ v, Dw 2 f v = false) (v : Nat) : f (v + 2) = f v := by
  have a := h v
  have a' : xor (f v) (f (v + 2)) = false := a
  revert a'; cases f v <;> cases f (v + 2) <;> intro e <;> first | rfl | exact absurd e (by decide)

theorem per2_mul (f : Nat → Bool) (hp : ∀ v, f (v + 2) = f v) (v : Nat) : ∀ k, f (v + 2 * k) = f v
  | 0 => rfl
  | k + 1 => by
    have e : v + 2 * (k + 1) = v + 2 * k + 2 := by rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [e, hp]; exact per2_mul f hp v k

theorem par (w : Nat) : (∃ k, w = 2 * k) ∨ (∃ k, w = 2 * k + 1) := by
  induction w with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk, Nat.mul_succ]⟩

/-- **Second differences of a period-2 function vanish.** -/
theorem D2_per2 (f : Nat → Bool) (hp : ∀ v, f (v + 2) = f v) (w1 w2 v : Nat) : Dw w1 (Dw w2 f) v = false := by
  show xor (xor (f v) (f (v + w2))) (xor (f (v + w1)) (f (v + w1 + w2))) = false
  have hm := per2_mul f hp
  rcases par w1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases par w2 with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [ha, hb]
  · rw [hm v b, hm v a, hm (v + 2 * a) b, hm v a]; cases f v <;> rfl
  · have e1 : v + (2 * b + 1) = v + 1 + 2 * b := by rw [Nat.add_assoc, Nat.add_comm (2 * b) 1, ← Nat.add_assoc]
    have e2 : v + 2 * a + (2 * b + 1) = v + 1 + 2 * (a + b) := by rw [Nat.mul_add]; lib_nat
    rw [e1, e2, hm (v + 1) b, hm v a, hm (v + 1) (a + b)]; cases f v <;> cases f (v + 1) <;> rfl
  · have e1 : v + (2 * a + 1) = v + 1 + 2 * a := by rw [Nat.add_assoc, Nat.add_comm (2 * a) 1, ← Nat.add_assoc]
    have e2 : v + (2 * a + 1) + 2 * b = v + 1 + 2 * (a + b) := by rw [Nat.mul_add]; lib_nat
    rw [e2, e1, hm v b, hm (v + 1) a, hm (v + 1) (a + b)]; cases f v <;> cases f (v + 1) <;> rfl
  · have e1 : v + (2 * b + 1) = v + 1 + 2 * b := by rw [Nat.add_assoc, Nat.add_comm (2 * b) 1, ← Nat.add_assoc]
    have e3 : v + (2 * a + 1) = v + 1 + 2 * a := by rw [Nat.add_assoc, Nat.add_comm (2 * a) 1, ← Nat.add_assoc]
    have e2 : v + (2 * a + 1) + (2 * b + 1) = v + 2 * (a + b + 1) := by rw [Nat.mul_add, Nat.mul_add]; lib_nat
    rw [e2, e1, e3, hm (v + 1) b, hm (v + 1) a, hm v (a + b + 1)]; cases f v <;> cases f (v + 1) <;> rfl

/-- **Same second difference, same pair coefficients.** -/
theorem pair_eq (h h' : Nat → Bool) (hd : ∀ v, Dpow 1 2 h v = Dpow 1 2 h' v) (w1 w2 v : Nat) :
    Dw w1 (Dw w2 h) v = Dw w1 (Dw w2 h') v := by
  have z : ∀ u, Dw 2 (xf h h') u = false := by
    intro u
    rw [Dw_xf, Dw2_pow, Dw2_pow, hd u]
    cases Dpow 1 2 h' u <;> rfl
  have q := D2_per2 (xf h h') (per2_of _ z) w1 w2 v
  have e : Dw w1 (Dw w2 (xf h h')) v = xor (Dw w1 (Dw w2 h) v) (Dw w1 (Dw w2 h') v) := by
    rw [Dw_congr w1 _ _ (fun u => Dw_xf w2 h h' u)]
    show Dw w1 (xf (Dw w2 h) (Dw w2 h')) v = _
    rw [Dw_xf]
  rw [e] at q
  revert q; cases Dw w1 (Dw w2 h) v <;> cases Dw w1 (Dw w2 h') v <;> intro q <;> first | rfl | exact absurd q (by decide)

end LibAccMixPair

#print axioms LibAccMixPair.xf
#print axioms LibAccMixPair.Dw_xf
#print axioms LibAccMixPair.per2_of
#print axioms LibAccMixPair.per2_mul
#print axioms LibAccMixPair.par
#print axioms LibAccMixPair.D2_per2
#print axioms LibAccMixPair.pair_eq
