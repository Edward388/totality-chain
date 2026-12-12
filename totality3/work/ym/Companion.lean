/-
  ym/Companion — T45, G35b-2 (step D2d, part 1): coefficient-level Pascal step for the linear-form powers:
  mulLin (linC d a b) a b = linC (d + 1) a b, hence iterLin (s · linC 0 a b) a b D = s · linC D a b.
  Lean 4 core only, no axioms.
-/
import ym.MatTrace

namespace Companion

open DetChain LibRing LibSum Homog HomogId MatId

variable {R : Type} (K : CRing R)

theorem mulLin_linC (d : Nat) (a b : R) : ∀ m, mulLin K (linC K d a b) a b m = linC K (d + 1) a b m
  | 0 => by
    show K.mul b (K.mul (castN K (LibBinom.C d 0)) (K.mul (pw K a 0) (pw K b (d - 0))))
      = K.mul (castN K (LibBinom.C (d + 1) 0)) (K.mul (pw K a 0) (pw K b (d + 1 - 0)))
    rw [LibBinom.C_zero_right, LibBinom.C_zero_right]
    show K.mul b (K.mul _ (K.mul K.one (pw K b d))) = K.mul _ (K.mul K.one (K.mul (pw K b d) b)); lib_ring
  | m + 1 => by
    show K.add (K.mul a (linC K d a b m)) (K.mul b (linC K d a b (m + 1))) = linC K (d + 1) a b (m + 1)
    have ts := LibBinom.T_succ K a b d m
    rw [show 1 + m = m + 1 by lib_nat] at ts
    show _ = LibBinom.T K a b (d + 1) (m + 1)
    rw [ts]
    have hU : K.mul b (linC K d a b (m + 1)) = LibBinom.U K a b d m := by
      show K.mul b (K.mul (castN K (LibBinom.C d (m + 1))) (K.mul (pw K a (m + 1)) (pw K b (d - (m + 1)))))
        = K.mul (castN K (LibBinom.C d (m + 1))) (K.mul (pw K a (m + 1)) (pw K b (d - m)))
      cases Nat.lt_or_ge m d with
      | inl hl =>
        rw [LibBinom.sub_succ_eq hl]
        show _ = K.mul _ (K.mul _ (K.mul (pw K b (d - (m + 1))) b)); lib_ring
      | inr hg =>
        obtain ⟨j, e⟩ : ∃ j, m + 1 = d + 1 + j := by
          cases Nat.lt_or_ge d m with
          | inl h => obtain ⟨j, e⟩ := lt_split h; exact ⟨j + 1, by rw [e]; lib_nat⟩
          | inr h => exact ⟨0, by rw [Nat.le_antisymm hg h]⟩
        rw [e, LibBinom.C_gt]; show K.mul b (K.mul K.zero _) = K.mul K.zero _; lib_ring
    rw [hU]
    show K.add (K.mul a (LibBinom.T K a b d m)) _ = K.add (K.mul (LibBinom.T K a b d m) a) _
    rw [K.mul_comm a]

/-- scalar multiples pass through mulLin -/
theorem mulLin_smul (s : R) (c c' : Nat → R) (hc : ∀ i, c' i = K.mul s (c i)) (a b : R) :
    ∀ m, mulLin K c' a b m = K.mul s (mulLin K c a b m)
  | 0 => by show K.mul b (c' 0) = K.mul s (K.mul b (c 0)); rw [hc]; lib_ring
  | m + 1 => by
    show K.add (K.mul a (c' m)) (K.mul b (c' (m + 1))) = K.mul s (K.add (K.mul a (c m)) (K.mul b (c (m + 1))))
    rw [hc, hc]; lib_ring

/-- iterLin of a scalar multiple of linC 0 -/
theorem iter_linC (s : R) (c : Nat → R) (a b : R) (hc : ∀ i, c i = K.mul s (linC K 0 a b i)) : ∀ D m,
    iterLin K c a b D m = K.mul s (linC K D a b m)
  | 0, m => hc m
  | D + 1, m => by
    show mulLin K (iterLin K c a b D) a b m = _
    rw [mulLin_smul K s (linC K D a b) _ (fun i => iter_linC s c a b hc D i), mulLin_linC]

end Companion

#print axioms Companion.mulLin_linC
#print axioms Companion.iter_linC
