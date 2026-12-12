/-
  hodge/Pullback.lean — T41 cycle 92: Fermat pullback at character level, every m.

  Lean 4 core plus hodge/FermatGens (tsum), ESChain (rem_eq_mod), FTAChain (rem_spec, rem_add_mul),
  QRChain (rem_of_lt), lib/Semi. For m = e·m′ (e ≥ 1, m′ ≥ 1):
    rem_scale      ⟨e·x⟩_{e m′} = e·⟨x⟩_{m′}
    tsum_scale     T^{(m)}_t(e·c) = e · T^{(m′)}_t(c)
    pull_hodge     2T^{(m′)}_t(c) = |c|·m′  ⇒  2T^{(m)}_t(e·c) = |c|·m
  so the e-multiple of a Hodge character of X_{m′} is a Hodge character of X_m (the cycle half: pullback
  along X_m → X_{m′}, x ↦ x^e, preserves algebraicity — cited).
-/
import hodge.FermatGens
import ESChain
import lib.Semi

namespace Pullback
open FTAChain FrobChain QRChain ESChain FermatGens

theorem rem_scale (e' m' x : Nat) :
    rem ((e' + 1) * (m' + 1)) ((e' + 1) * x) = (e' + 1) * rem (m' + 1) x := by
  have ⟨q, r, k, hx, hr, hrem⟩ := rem_spec m' x
  have hM : (e' + 1) * (m' + 1) = (e' * (m' + 1) + m') + 1 := by lib_nat
  rw [hrem, hM, hx]
  have e1 : (e' + 1) * (q * (m' + 1) + r) = q * ((e' * (m' + 1) + m') + 1) + (e' + 1) * r := by lib_nat
  rw [e1, rem_add_mul]
  apply rem_of_lt
  -- (e'+1) r < (e'+1)(m'+1) since r < m' + 1
  have lt : (e' + 1) * r < (e' + 1) * (m' + 1) := by
    have hr' : r + 1 ≤ m' + 1 := by rw [← hr]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) r
    have : (e' + 1) * r + (e' + 1) ≤ (e' + 1) * (m' + 1) := by
      rw [show (e' + 1) * r + (e' + 1) = (e' + 1) * (r + 1) by lib_nat]
      exact Nat.mul_le_mul_left _ hr'
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ e')) this
  rw [← hM]; exact lt

theorem tsum_scale (e' m' t : Nat) : ∀ c : List Nat,
    tsum ((e' + 1) * (m' + 1)) t (c.map (fun x => (e' + 1) * x)) = (e' + 1) * tsum (m' + 1) t c
  | [] => rfl
  | a :: c => by
    show (t * ((e' + 1) * a)) % ((e' + 1) * (m' + 1)) + tsum ((e' + 1) * (m' + 1)) t (c.map (fun x => (e' + 1) * x))
      = (e' + 1) * ((t * a) % (m' + 1) + tsum (m' + 1) t c)
    rw [tsum_scale e' m' t c]
    have hM : (e' + 1) * (m' + 1) = (e' * (m' + 1) + m') + 1 := by lib_nat
    have h1 : (t * ((e' + 1) * a)) % ((e' + 1) * (m' + 1)) = (e' + 1) * ((t * a) % (m' + 1)) := by
      rw [hM, ← rem_eq_mod, ← rem_eq_mod, ← hM, show t * ((e' + 1) * a) = (e' + 1) * (t * a) by lib_nat]
      exact rem_scale e' m' (t * a)
    rw [h1]; lib_nat

theorem len_map (f : Nat → Nat) : ∀ c : List Nat, (c.map f).length = c.length
  | [] => rfl
  | _ :: c => congrArg Nat.succ (len_map f c)

/-- **Pullback of a Hodge character.** -/
theorem pull_hodge (e' m' t : Nat) (c : List Nat)
    (h : tsum (m' + 1) t c + tsum (m' + 1) t c = c.length * (m' + 1)) :
    tsum ((e' + 1) * (m' + 1)) t (c.map (fun x => (e' + 1) * x))
      + tsum ((e' + 1) * (m' + 1)) t (c.map (fun x => (e' + 1) * x))
      = (c.map (fun x => (e' + 1) * x)).length * ((e' + 1) * (m' + 1)) := by
  rw [tsum_scale, len_map]
  have e : (e' + 1) * tsum (m' + 1) t c + (e' + 1) * tsum (m' + 1) t c
      = (e' + 1) * (tsum (m' + 1) t c + tsum (m' + 1) t c) := by lib_nat
  rw [e, h]; lib_nat

end Pullback

#print axioms Pullback.rem_scale
#print axioms Pullback.tsum_scale
#print axioms Pullback.len_map
#print axioms Pullback.pull_hodge
