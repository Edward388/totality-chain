/-
  lang/H1Vec — T51 / G4 (b1) at all n, (sw3) for the class (1, 0, 1): **the vectors of value 1 of N(x) + N(y) over
  O = ℤ[θ] are (±1, 0) and (0, ±1)**, so r_(1,0,1)(1) = 4 = |O^×|·2 (Euc11.nrm_cast / nrm_zero, Unit11.unit).
    nat_one   a + b = 1 in ℕ ⇒ (a, b) = (1, 0) or (0, 1)
    unit_of   N z = 1 (as nrm) ⇒ z = ±1
    h1_vec    N x + N y = 1 ⇒ (x = ±1 ∧ y = 0) ∨ (x = 0 ∧ y = ±1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Unit11
import lang.HermMin

namespace H1Vec

open Euc11 (en nrm)

theorem nat_one (a : Nat) : ∀ b : Nat, a + b = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)
  | 0, h => Or.inl ⟨h, rfl⟩
  | b + 1, h => by
    have h' : a + b = 0 := Nat.succ.inj h
    have hb : b = 0 := HermMin.add_zero_right a b h'
    rw [hb] at h'
    exact Or.inr ⟨h', by rw [hb]⟩

theorem unit_of (z : Int × Int) (h : nrm z = 1) : z = (1, 0) ∨ z = (-1, 0) :=
  Unit11.unit z ((Euc11.nrm_cast z).symm.trans (congrArg Int.ofNat h))

theorem h1_vec (x y : Int × Int) (h : en x + en y = 1) :
    ((x = (1, 0) ∨ x = (-1, 0)) ∧ y = (0, 0)) ∨ (x = (0, 0) ∧ (y = (1, 0) ∨ y = (-1, 0))) := by
  rw [← Euc11.nrm_cast x, ← Euc11.nrm_cast y] at h
  have h' : nrm x + nrm y = 1 := Int.ofNat.inj h
  rcases nat_one (nrm x) (nrm y) h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨unit_of x e1, Euc11.nrm_zero y e2⟩
  · exact Or.inr ⟨Euc11.nrm_zero x e1, unit_of y e2⟩

end H1Vec

#print axioms H1Vec.nat_one
#print axioms H1Vec.unit_of
#print axioms H1Vec.h1_vec
