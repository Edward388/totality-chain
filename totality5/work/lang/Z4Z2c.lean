/-
  lang/Z4Z2c — T43, cycle 423: translation τ_P by P = (ab, ab(a + b)) on {O} ∪ 𝔽_p² for y² = x(x + a²)(x + b²), and τ_P² = σ₀.

    tauP       O ↦ P,  P ↦ (0, 0),  −P ↦ O,  (x, y) ↦ (txl, tyl) with λ = (y − ab(a + b))/(x − ab) (x ≠ ab),  off the curve: identity
    tauP2      τ_P(τ_P Q) = G5Two.tau (a² + b²) (a²b²) Q  for every Q   (cases O, ±P, (0, 0), generic via Z4Z2.tt_x/tt_y)
    onE_tauP   τ_P preserves the curve
  Hypotheses: a, b, a + b ≠ 0, 2 ≠ 0. Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Z4Z2

namespace Z4Z2c

open FTAChain ZMod YMChain ConicSum G4Gen G4Map Z4Z2
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat) (a b : Zp (2 * m + 1 + 1))

def tauP : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))
  | none => some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))
  | some p => if (ring (2 * m + 1 + 1)).mul p.2 p.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul p.1 p.1))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) p.1) then
      (if p.1 = (ring (2 * m + 1 + 1)).mul (a) (b) then (if p.2 = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) then some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) else none)
       else some (txl m a b p.1 ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add p.2 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add p.1 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))), tyl m a b p.1 ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add p.2 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add p.1 ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))))))
    else some p

theorem tauP_some (x y : Zp (2 * m + 1 + 1)) : tauP m a b (some (x, y)) =
    if (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x) then
      (if x = (ring (2 * m + 1 + 1)).mul (a) (b) then (if y = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) then some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) else none)
       else some (txl m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))), tyl m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))))))
    else some (x, y) := rfl

section Hyp

theorem hX (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul (a) (b) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  rcases mul_eq_zero m hpr _ _ e with e1 | e1
  · exact ha e1
  · exact hb e1

theorem hY (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add (a) (b) ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  rcases mul_eq_zero m hpr _ _ e with e1 | e1
  · exact hX m a b hpr ha hb e1
  · exact hab e1

theorem onP : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (a) (b)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (a) (b))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) := by lib_ring
theorem onT : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).zero)) := by lib_ring

theorem l0_eq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) = (ring (2 * m + 1 + 1)).add (a) (b) := by
  have hX' : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hX m a b hpr ha hb (by
    calc (ring (2 * m + 1 + 1)).mul (a) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)
  have ei := iv_mul_self m hpr _ hX'
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))) = i at ei ⊢
  have h : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) i) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b)))) ((ring (2 * m + 1 + 1)).mul (a) (b)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  rcases mul_eq_zero m hpr _ _ h with e | e
  · exact sub0 m _ _ e
  · exact absurd e (hX m a b hpr ha hb)

theorem tauP_O : tauP m a b none = some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) := rfl

theorem tauP_P : tauP m a b (some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) := by
  rw [tauP_some, ite_pos' _ _ (onP m a b), ite_pos' _ _ rfl, ite_pos' _ _ rfl]

theorem tauP_T (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : tauP m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) := by
  rw [tauP_some, ite_pos' _ _ (onT m a b), ite_neg' _ _ (fun e => hX m a b hpr ha hb e.symm), l0_eq m a b hpr ha hb]
  apply congrArg some; apply Prod.ext
  · show txl m a b (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).mul (a) (b); unfold txl; lib_ring
  · show tyl m a b (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))); unfold tyl; lib_ring

theorem tauP_mP (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add (a) (b) ≠ (ring (2 * m + 1 + 1)).zero) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) : tauP m a b (some ((ring (2 * m + 1 + 1)).mul (a) (b), (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) = none := by
  have hne : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ≠ (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) := fun e => hY m a b hpr ha hb hab (by
    have h : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) = (ring (2 * m + 1 + 1)).zero := by
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring
    rcases mul_eq_zero m hpr _ _ h with e1 | e1
    · exact absurd e1 h2
    · exact e1)
  rw [tauP_some, ite_pos' _ _ (by lib_ring), ite_pos' _ _ rfl, ite_neg' _ _ hne]

end Hyp

theorem tauP2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add (a) (b) ≠ (ring (2 * m + 1 + 1)).zero) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (Q : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    tauP m a b (tauP m a b Q) = G5Two.tau m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q := by
  have hXn := hX m a b hpr ha hb
  have hYn := hY m a b hpr ha hb hab
  have hBX : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (a) (b)) := by lib_ring
  have eiX := iv_mul_self m hpr _ hXn
  cases Q with
  | none => rw [tauP_O, tauP_P m a b]; rfl
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x)
    · by_cases hx : x = (ring (2 * m + 1 + 1)).mul (a) (b)
      · rw [hx] at hc ⊢
        have hyy : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) = (ring (2 * m + 1 + 1)).zero := by
          calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (a) (b)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (a) (b))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))))) := by lib_ring
            _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
        rw [G5Two.tau_gen m _ _ _ y hc hXn]
        by_cases hy : y = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))
        · rw [hy, tauP_P m a b, tauP_T m a b hpr ha hb]
          apply congrArg some; apply Prod.ext
          · show (ring (2 * m + 1 + 1)).mul (a) (b) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) (iv m ((ring (2 * m + 1 + 1)).mul (a) (b)))
            rw [hBX]; calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) := by rw [eiX]; lib_ring
              _ = _ := by lib_ring
          · show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))))))
            rw [hBX]; calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))))) := by rw [eiX]; lib_ring
              _ = _ := by lib_ring
        · have hyn : y = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) := by
            rcases mul_eq_zero m hpr _ _ hyy with e | e
            · exact absurd (sub0 m _ _ e) hy
            · calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) := by lib_ring
                _ = _ := by rw [e]; lib_ring
          rw [tauP_some, ite_pos' _ _ hc, ite_pos' _ _ rfl, ite_neg' _ _ hy, tauP_O]
          apply congrArg some; apply Prod.ext
          · show (ring (2 * m + 1 + 1)).mul (a) (b) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) (iv m ((ring (2 * m + 1 + 1)).mul (a) (b)))
            rw [hBX]; calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) := by rw [eiX]; lib_ring
              _ = _ := by lib_ring
          · show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))))))
            rw [hBX, hyn]; calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).mul (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)))) := by rw [eiX]; lib_ring
              _ = _ := by lib_ring
      · have hD : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hx (sub0 m _ _ e)
        have hu := iv_mul_self m hpr _ hD
        have hyl : y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) := by
          calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) := by rw [hu]; lib_ring
            _ = _ := by lib_ring
        have hG := Gx_zero m a b hpr x y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) hc hyl hx
        have hon := on_t m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) hG
        rw [tauP_some, ite_pos' _ _ hc, ite_neg' _ _ hx]
        by_cases htx : txl m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) = (ring (2 * m + 1 + 1)).mul (a) (b)
        · have hx0 := tx_X m a b hpr x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) hG hx (fun e => by
            rcases mul_eq_zero m hpr _ _ e with e1 | e1
            · exact h2 e1
            · exact hYn e1) htx
          have hy0 : y = (ring (2 * m + 1 + 1)).zero := by
            rw [hx0] at hc
            exact G5Two.y0 m hpr y (by rw [hc]; lib_ring)
          have hty : tyl m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) := by
            have e : tyl m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).neg (txl m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b)))) := rfl
            rw [e, htx]; lib_ring
          rw [htx, hty, tauP_mP m a b hpr ha hb hab h2, hx0, hy0, G5Two.tau_T]
        · have hx0 : x ≠ (ring (2 * m + 1 + 1)).zero := fun e => htx (by
            have hy0 : y = (ring (2 * m + 1 + 1)).zero := by
              rw [e] at hc
              exact G5Two.y0 m hpr y (by rw [hc]; lib_ring)
            rw [e, hy0, l0_eq m a b hpr ha hb]; unfold txl; lib_ring)
          rw [tauP_some, ite_pos' _ _ hon, ite_neg' _ _ htx, G5Two.tau_gen m _ _ x y hc hx0]
          have hv := iv_mul_self m hpr _ (fun e => htx (sub0 m _ _ e))
          have hw := iv_mul_self m hpr _ hx0
          apply congrArg some; apply Prod.ext
          · exact tt_x m a b hpr x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) _ _ hG hv hw
          · show _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))
            rw [tt_y m a b hpr x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) _ _ hG hv hw, ← hyl]
    · rw [tauP_some, ite_neg' _ _ hc, tauP_some, ite_neg' _ _ hc, G5Two.tau_off m _ _ x y hc]

theorem onE_tauP (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (Q : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) (tauP m a b Q) = G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q := by
  cases Q with
  | none => rw [tauP_O]; exact G5Two.onE_on m _ _ _ _ (onP m a b)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x)
    · rw [G5Two.onE_on m _ _ x y hc]
      by_cases hx : x = (ring (2 * m + 1 + 1)).mul (a) (b)
      · rw [hx] at hc ⊢
        by_cases hy : y = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))
        · rw [hy, tauP_P m a b]; exact G5Two.onE_on m _ _ _ _ (onT m a b)
        · rw [tauP_some, ite_pos' _ _ hc, ite_pos' _ _ rfl, ite_neg' _ _ hy]; rfl
      · have hD : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hx (sub0 m _ _ e)
        have hu := iv_mul_self m hpr _ hD
        have hyl : y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) := by
          calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b))))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) := by rw [hu]; lib_ring
            _ = _ := by lib_ring
        have hG := Gx_zero m a b hpr x y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) hc hyl hx
        rw [tauP_some, ite_pos' _ _ hc, ite_neg' _ _ hx]
        exact G5Two.onE_on m _ _ _ _ (on_t m a b x ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (a) (b))))) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (b)))))) hG)
    · rw [tauP_some, ite_neg' _ _ hc]

end Z4Z2c

#print axioms Z4Z2c.tauP_some
#print axioms Z4Z2c.l0_eq
#print axioms Z4Z2c.tauP_T
#print axioms Z4Z2c.tauP_mP
#print axioms Z4Z2c.tauP2
#print axioms Z4Z2c.onE_tauP
