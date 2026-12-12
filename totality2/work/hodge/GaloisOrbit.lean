/-
  hodge/GaloisOrbit.lean — T41 cycle 118: Hodge characters are closed under the Galois action, every m.

  Lean 4 core plus hodge/FermatGens (tsum), ESChain (rem_eq_mod), QRChain (rem lemmas).
    mul_mod      ⟨s·⟨t·x⟩_m⟩_m = ⟨(s t)·x⟩_m
    tsum_twist   T_s(t·c) = T_{st}(c)        (t·c = (⟨t c_i⟩_m)_i)
    twist_hodge  2T_{st}(c) = |c| m  ⇒  2T_s(t·c) = |t·c| m
  Since st runs over the units when s does (t a unit), the unit multiples of a Hodge character are Hodge:
  every statement about one character of an orbit holds for the whole orbit (used implicitly in the
  reach measurements and in Fermat25Std.std_orbit).
-/
import hodge.Pullback

namespace GaloisOrbit
open FTAChain FrobChain QRChain ESChain FermatGens Pullback

def twist (m t : Nat) (c : List Nat) : List Nat := c.map (fun x => (t * x) % m)

theorem mul_mod (m' s t x : Nat) :
    (s * ((t * x) % (m' + 1))) % (m' + 1) = ((s * t) * x) % (m' + 1) := by
  rw [← rem_eq_mod, ← rem_eq_mod, ← rem_eq_mod]
  rw [rem_mul_congr' m' _ _ s (rem_idem m' _), show s * (t * x) = s * t * x from (nmul_assoc s t x).symm]

theorem tsum_twist (m' s t : Nat) : ∀ c : List Nat,
    tsum (m' + 1) s (twist (m' + 1) t c) = tsum (m' + 1) (s * t) c
  | [] => rfl
  | x :: c => by
    show (s * ((t * x) % (m' + 1))) % (m' + 1) + tsum (m' + 1) s (twist (m' + 1) t c)
      = ((s * t) * x) % (m' + 1) + tsum (m' + 1) (s * t) c
    rw [mul_mod, tsum_twist m' s t c]

theorem twist_hodge (m' s t : Nat) (c : List Nat)
    (h : tsum (m' + 1) (s * t) c + tsum (m' + 1) (s * t) c = c.length * (m' + 1)) :
    tsum (m' + 1) s (twist (m' + 1) t c) + tsum (m' + 1) s (twist (m' + 1) t c)
      = (twist (m' + 1) t c).length * (m' + 1) := by
  unfold twist at *
  rw [len_map]
  have := tsum_twist m' s t c
  unfold twist at this
  rw [this]; exact h

end GaloisOrbit

#print axioms GaloisOrbit.mul_mod
#print axioms GaloisOrbit.tsum_twist
#print axioms GaloisOrbit.twist_hodge
