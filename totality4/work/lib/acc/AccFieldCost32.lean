/-
  lib/acc/AccFieldCost32.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F32: the cost bound FC
  of the counted fold (AccSatCostB11) in closed form. If every layer has G ≤ Gm gates, CA j a W ≤ C, TA j a ≤ U
  (1 ≤ U) and WA j W ≤ V, then with L layers
      FC a W Ls t D ≤ L · (Gm·C + t·U^(FS V Ls D) · (D·(V + 1)^L·(V + 2) + 2))                      (fc_le)
  (FS ≤ D·(V + 1)^L, AccFieldCost31): every layer costs its gates plus the running term count (at most t·U^FS) times
  the running width (at most D·(V + 1)^L) times V + 2.
    LayOK2, bnd, bnd_mono, fc_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost31

namespace LibAccFieldCost32
open LibAccSatCostB9 LibAccSatCostB11 LibAccLayerNorm LibAccB3Cube LibAccFieldCost2 LibAccFieldCost31

/-- every layer's gates, cost and growth are within Gm, C, U, V. -/
def LayOK2 (a W Gm C U V : Nat) : List Layer → Prop
  | [] => True
  | (j, G, _) :: Ls => G ≤ Gm ∧ CA j a W ≤ C ∧ TA j a ≤ U ∧ WA j W ≤ V ∧ LayOK2 a W Gm C U V Ls

/-- the per-layer bound. -/
def bnd (Gm C V T Dm : Nat) : Nat := Gm * C + T * (Dm * (V + 2) + 2)

theorem bnd_mono (Gm C V : Nat) {T T' Dm Dm' : Nat} (h1 : T ≤ T') (h2 : Dm ≤ Dm') :
    bnd Gm C V T Dm ≤ bnd Gm C V T' Dm' :=
  Nat.add_le_add_left (Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 2)) _

/-- **The cost bound in closed form.** -/
theorem fc_le (a W Gm C U V : Nat) (hU : 1 ≤ U) : ∀ (Ls : List Layer), LayOK2 a W Gm C U V Ls → ∀ t D,
    FC a W Ls t D ≤ Ls.length * bnd Gm C V (t * U ^ (FS V Ls D)) (D * (V + 1) ^ Ls.length)
  | [], _, _, _ => Nat.zero_le _
  | (j, G, g) :: Ls, h, t, D => by
    obtain ⟨hG, hC, hT, hW, hL⟩ := h
    show G * CA j a W + t * (D * TA j a ^ D * (WA j W + 2) + 2 * TA j a ^ D) +
        FC a W Ls (t * TA j a ^ D) (D * WA j W) ≤
      (Ls.length + 1) * bnd Gm C V (t * U ^ (D + FS V Ls (D * V))) (D * (V + 1) ^ (Ls.length + 1))
    have ih := fc_le a W Gm C U V hU Ls hL (t * TA j a ^ D) (D * WA j W)
    have hT1 : t * TA j a ^ D ≤ t * U ^ D := Nat.mul_le_mul_left t (pow_base' hT D)
    have hTall : t * U ^ D * U ^ FS V Ls (D * V) = t * U ^ (D + FS V Ls (D * V)) := by
      rw [pow_add' U D]; generalize U ^ D = x; generalize U ^ FS V Ls (D * V) = y; lib_nat
    have hpos : 1 ≤ U ^ FS V Ls (D * V) := pow_le_exp' hU (Nat.zero_le _)
    have hT2 : t * TA j a ^ D ≤ t * U ^ (D + FS V Ls (D * V)) :=
      Nat.le_trans hT1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.le_trans (Nat.mul_le_mul_left _ hpos) (Nat.le_of_eq hTall)))
    have hT3 : t * TA j a ^ D * U ^ FS V Ls (D * WA j W) ≤ t * U ^ (D + FS V Ls (D * V)) :=
      Nat.le_trans (Nat.mul_le_mul hT1 (pow_le_exp' hU (fs_mono V Ls (Nat.mul_le_mul_left D hW))))
        (Nat.le_of_eq hTall)
    have hp : 1 ≤ (V + 1) ^ Ls.length := pow_le_exp' (Nat.le_add_left 1 V) (Nat.zero_le _)
    have hV1 : V ≤ V + 1 := Nat.le_succ V
    have eD : D * (V + 1) ^ (Ls.length + 1) = D * (V + 1) * (V + 1) ^ Ls.length := by
      show D * ((V + 1) ^ Ls.length * (V + 1)) = _
      generalize (V + 1) ^ Ls.length = x; lib_nat
    have hD1 : D ≤ D * (V + 1) ^ (Ls.length + 1) := by
      rw [eD]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one D).symm)
        (Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_add_left 1 V))
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hp)))
    have hD2 : D * WA j W * (V + 1) ^ Ls.length ≤ D * (V + 1) ^ (Ls.length + 1) := by
      rw [eD]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D (Nat.le_trans hW hV1))
    have hhead : G * CA j a W + t * (D * TA j a ^ D * (WA j W + 2) + 2 * TA j a ^ D) ≤
        bnd Gm C V (t * U ^ (D + FS V Ls (D * V))) (D * (V + 1) ^ (Ls.length + 1)) := by
      have e : t * (D * TA j a ^ D * (WA j W + 2) + 2 * TA j a ^ D) = t * TA j a ^ D * (D * (WA j W + 2) + 2) := by
        generalize TA j a ^ D = x; generalize WA j W = w; lib_nat
      rw [e]
      exact Nat.add_le_add (Nat.mul_le_mul hG hC)
        (Nat.mul_le_mul hT2 (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.add_le_add_right hW 2)) 2))
    have hrest : FC a W Ls (t * TA j a ^ D) (D * WA j W) ≤
        Ls.length * bnd Gm C V (t * U ^ (D + FS V Ls (D * V))) (D * (V + 1) ^ (Ls.length + 1)) := by
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (bnd_mono Gm C V hT3 hD2))
    refine Nat.le_trans (Nat.add_le_add hhead hrest) (Nat.le_of_eq ?_)
    generalize bnd Gm C V (t * U ^ (D + FS V Ls (D * V))) (D * (V + 1) ^ (Ls.length + 1)) = b
    lib_nat

end LibAccFieldCost32

#print axioms LibAccFieldCost32.bnd_mono
#print axioms LibAccFieldCost32.fc_le
