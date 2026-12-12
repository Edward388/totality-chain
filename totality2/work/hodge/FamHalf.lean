/-
  hodge/FamHalf.lean — T41 cycle 1213 (after G749): the hypothesis x₀ ≠ 1 of FamIndec3.fam_indec is necessary.
  If 1 + 14·i₀ = p (x₀ = 1, i.e. p ≡ 1 mod 14), the moved element of F_p is 7p = m/2, which is balanced by itself:
    half_mem   7p ∈ fam p i₀
    half_bal7  bal (14p) [7p] = true
  so F_p = [7p] ⊔ (rest) splits (e.g. p = 29, 43, 71).

  Lean 4 core plus hodge/FamStab (gl_mem'), hodge/GcdHand (half_bal_even).
-/
import hodge.FamStab

namespace FamHalf
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamStab

theorem half_mem (p i0 : Nat) (hi : i0 < p) (hx : 1 + 14 * i0 = p) : 7 * p ∈ fam p i0 := by
  have := gl_mem' (fun k => if Nat.beq k i0 then 1 + 14 * k + 6 * p else 1 + 14 * k) p i0 hi
  have hv : (if Nat.beq i0 i0 = true then 1 + 14 * i0 + 6 * p else 1 + 14 * i0) = 7 * p := by
    rw [beq_refl']; show 1 + 14 * i0 + 6 * p = 7 * p; rw [hx]; lib_nat
  rw [hv] at this; exact this

theorem half_bal7 (p : Nat) (hp : 0 < p) : bal (14 * p) [7 * p] = true := by
  have h := half_bal_even (7 * p) (Nat.mul_pos (Nat.succ_pos 6) hp)
  rw [show 7 * p + 7 * p = 14 * p by lib_nat] at h
  exact h

end FamHalf

#print axioms FamHalf.half_mem
#print axioms FamHalf.half_bal7
