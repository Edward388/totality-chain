/-
  hodge/Conjugate.lean — T41 cycle 147: Hodge characters are closed under complex conjugation, every m.

  Lean 4 core plus hodge/GaloisOrbit (twist, mul_mod), lib/Semi.
  Conjugation is the twist by m − 1 (≡ −1): ⟨s⟨(m−1)x⟩⟩ + ⟨sx⟩ = m when m ∤ sx, so
      T_s(c̄) + T_s(c) = |c|·m,   hence   2T_s(c) = |c|m  ⇒  2T_s(c̄) = |c|m
  (c̄ = (m−1)·c mod m; H^{p,q} ↔ H^{q,p}).
-/
import hodge.GaloisOrbit
import lib.Semi

namespace Conjugate
open FTAChain FrobChain QRChain ESChain FermatGens GaloisOrbit

theorem pair_gen (m' a b : Nat) (h0 : rem (m' + 1) (a + b) = 0) (hb : ¬ Dv (m' + 1) b) :
    a % (m' + 1) + b % (m' + 1) = m' + 1 := by
  rw [← rem_eq_mod, ← rem_eq_mod]
  have hx := rem_lt' m' a
  have hy := rem_lt' m' b
  have z : rem (m' + 1) (rem (m' + 1) a + rem (m' + 1) b) = 0 := by
    rw [rem_add_congr2 m' _ a _ b (rem_idem m' _) (rem_idem m' _)]; exact h0
  have hy0 : rem (m' + 1) b ≠ 0 := fun e => hb (dv_of_rem_zero _ _ e)
  cases dv_of_rem_zero _ _ z with
  | intro q hq =>
    match q, hq with
    | 0, hq => rw [Nat.zero_mul] at hq; exact absurd (Nat.eq_zero_of_add_eq_zero_left hq) hy0
    | 1, hq => rw [hq, Nat.one_mul]
    | q + 2, hq =>
      have l : rem (m' + 1) a + rem (m' + 1) b < (m' + 1) + (m' + 1) := Nat.add_lt_add hx hy
      have g : (m' + 1) + (m' + 1) ≤ (q + 2) * (m' + 1) := by
        rw [show (q + 2) * (m' + 1) = q * (m' + 1) + ((m' + 1) + (m' + 1)) by lib_nat]; exact Nat.le_add_left _ _
      rw [hq] at l; exact absurd (Nat.lt_of_lt_of_le l g) (Nat.lt_irrefl _)

def nz (m s : Nat) : List Nat → Prop
  | [] => True
  | x :: c => ¬ Dv m (s * x) ∧ nz m s c

theorem conj_sum (m' s : Nat) : ∀ c : List Nat, nz (m' + 1) s c →
    tsum (m' + 1) s (twist (m' + 1) m' c) + tsum (m' + 1) s c = c.length * (m' + 1)
  | [], _ => by show 0 + 0 = 0 * (m' + 1); rw [Nat.zero_mul]
  | x :: c, ⟨hx, hc⟩ => by
    have ih := conj_sum m' s c hc
    show (s * ((m' * x) % (m' + 1))) % (m' + 1) + tsum (m' + 1) s (twist (m' + 1) m' c)
        + ((s * x) % (m' + 1) + tsum (m' + 1) s c) = (c.length + 1) * (m' + 1)
    rw [mul_mod]
    have p := pair_gen m' (s * m' * x) (s * x) (by
      apply rem_zero_of_dv; exact ⟨s * x, by lib_nat⟩) hx
    have e : (s * m' * x) % (m' + 1) + tsum (m' + 1) s (twist (m' + 1) m' c) + ((s * x) % (m' + 1) + tsum (m' + 1) s c)
        = ((s * m' * x) % (m' + 1) + (s * x) % (m' + 1)) + (tsum (m' + 1) s (twist (m' + 1) m' c) + tsum (m' + 1) s c) := by
      lib_nat
    rw [e, p, ih]; lib_nat

/-- **Conjugation preserves the Hodge condition.** -/
theorem conj_hodge (m' s : Nat) (c : List Nat) (hnz : nz (m' + 1) s c)
    (h : tsum (m' + 1) s c + tsum (m' + 1) s c = c.length * (m' + 1)) :
    tsum (m' + 1) s (twist (m' + 1) m' c) + tsum (m' + 1) s (twist (m' + 1) m' c) = c.length * (m' + 1) := by
  have cs := conj_sum m' s c hnz
  apply add_left_cancel' (tsum (m' + 1) s c + tsum (m' + 1) s c)
  have e : tsum (m' + 1) s c + tsum (m' + 1) s c
      + (tsum (m' + 1) s (twist (m' + 1) m' c) + tsum (m' + 1) s (twist (m' + 1) m' c))
      = (tsum (m' + 1) s (twist (m' + 1) m' c) + tsum (m' + 1) s c)
        + (tsum (m' + 1) s (twist (m' + 1) m' c) + tsum (m' + 1) s c) := by lib_nat
  rw [e, cs, h]

end Conjugate

#print axioms Conjugate.pair_gen
#print axioms Conjugate.conj_sum
#print axioms Conjugate.conj_hodge
