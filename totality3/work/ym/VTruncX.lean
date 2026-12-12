/-
  ym/VTruncX — T45, G56e-4b5f (a): VTrunc.anti_box with the antidiagonal index L made explicit:
      T < n:                anti_T B_j = 4 y^{2(j+1+T)²} · AL L=T (j+1+T)                        (anti_lo)
      n = L + (m + 2):      anti_(L + 2(m+1)) B_j = 4 y^{2M²} · AL L M,  M = j+1+L+2(m+1)      (anti_hi)
  Lean 4 core only, no axioms.
-/
import ym.VTrunc

namespace VTruncX

open YMChain LinkIntegral SU2Char HeatPair VTrunc

variable {R : Type} (K : DetChain.CRing R)

theorem anti_lo (y : R) (n T j : Nat) (hlt : T < n) :
    anti K (B K (fun i => VFourG.g K y (j + i)) n) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))) (VXL.AL K (pwR K y 2) T (j + 1 + T)) := by
  have e1 : anti K (B K (fun i => VFourG.g K y (j + i)) n) T = anti K (fun i k => VAntiT.P K y j (0 + i) (0 + k)) T :=
    VAntiT.anti_on K T _ _ (fun i k hik => by
      rw [B_in K _ n i k (Nat.lt_of_le_of_lt (by rw [← hik]; exact Nat.le_add_right i k) hlt)
        (Nat.lt_of_le_of_lt (by rw [← hik]; exact Nat.le_add_left k i) hlt), Nat.zero_add, Nat.zero_add]
      rfl)
  rw [e1]
  have e2 := anti_val K y j T 0
  rw [show T + 2 * 0 = T by lib_nat] at e2
  exact e2

theorem anti_hi (y : R) (n L m j : Nat) (hL : m + 2 + L = n) :
    anti K (B K (fun i => VFourG.g K y (j + i)) n) (L + 2 * (m + 1))
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (L + 2 * (m + 1))) * (j + 1 + (L + 2 * (m + 1)))))))
          (VXL.AL K (pwR K y 2) L (j + 1 + (L + 2 * (m + 1)))) := by
  rw [peel_box K L (m + 1) (B K (fun i => VFourG.g K y (j + i)) n) (fun i k h => B_out K _ n i k (by
    rw [show L + (m + 1) + 1 = n by rw [← hL]; lib_nat] at h; exact h))]
  have e1 : anti K (fun i k => B K (fun i => VFourG.g K y (j + i)) n (m + 1 + i) (m + 1 + k)) L
      = anti K (fun i k => VAntiT.P K y j (m + 1 + i) (m + 1 + k)) L :=
    VAntiT.anti_on K L _ _ (fun i k hik => by
      have hi : m + 1 + i < n := by rw [← hL, ← hik]; show m + 1 + i + 1 ≤ m + 2 + (i + k); lib_nat_le
      have hk : m + 1 + k < n := by rw [← hL, ← hik]; show m + 1 + k + 1 ≤ m + 2 + (i + k); lib_nat_le
      rw [B_in K _ n _ _ hi hk]
      rfl)
  rw [e1]
  exact anti_val K y j L (m + 1)

end VTruncX

#print axioms VTruncX.anti_lo
#print axioms VTruncX.anti_hi
