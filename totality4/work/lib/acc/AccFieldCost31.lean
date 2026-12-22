/-
  lib/acc/AccFieldCost31.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F31: the term bound FT of
  the counted fold (AccSatCostB11) in closed form. If every layer has TA j a ≤ U (1 ≤ U) and WA j W ≤ V, then
      FT a W Ls t D ≤ t · U^(FS V Ls D),   FS V Ls D = D + D·V + D·V² + …  (one term per layer)   (ft_le)
      FS V Ls D ≤ D · (V + 1)^|Ls|                                                            (fs_le)
  With U = (a + 1)^(3^J) and V = 3^J·W (AccFieldCost30, all levels j ≤ J) this is the quasi-polynomial
  t·(a + 1)^(3^J·D·(3^J·W + 1)^L) factor of the build count.
    LayOK, FS, fs_mono, ft_le, fs_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost30

namespace LibAccFieldCost31
open LibAccSatCostB9 LibAccSatCostB11 LibAccLayerNorm LibAccB3Cube LibAccFieldCost2

/-- every layer's growth is within U and V. -/
def LayOK (a W U V : Nat) : List Layer → Prop
  | [] => True
  | (j, _, _) :: Ls => TA j a ≤ U ∧ WA j W ≤ V ∧ LayOK a W U V Ls

/-- the exponent sum. -/
def FS (V : Nat) : List Layer → Nat → Nat
  | [], _ => 0
  | _ :: Ls, D => D + FS V Ls (D * V)

theorem fs_mono (V : Nat) : ∀ (Ls : List Layer) {D D' : Nat}, D ≤ D' → FS V Ls D ≤ FS V Ls D'
  | [], _, _, _ => Nat.le_refl 0
  | _ :: Ls, _, _, h => Nat.add_le_add h (fs_mono V Ls (Nat.mul_le_mul_right V h))

/-- **The term bound in closed form.** -/
theorem ft_le (a W U V : Nat) (hU : 1 ≤ U) : ∀ (Ls : List Layer), LayOK a W U V Ls → ∀ t D,
    FT a W Ls t D ≤ t * U ^ (FS V Ls D)
  | [], _, t, _ => Nat.le_of_eq (Nat.mul_one t).symm
  | (j, _, _) :: Ls, h, t, D => by
    show FT a W Ls (t * TA j a ^ D) (D * WA j W) ≤ t * U ^ (D + FS V Ls (D * V))
    have ih := ft_le a W U V hU Ls h.2.2 (t * TA j a ^ D) (D * WA j W)
    have h1 : t * TA j a ^ D ≤ t * U ^ D := Nat.mul_le_mul_left t (pow_base' h.1 D)
    have h2 : U ^ FS V Ls (D * WA j W) ≤ U ^ FS V Ls (D * V) :=
      pow_le_exp' hU (fs_mono V Ls (Nat.mul_le_mul_left D h.2.1))
    refine Nat.le_trans ih (Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_eq ?_))
    rw [pow_add' U D]
    generalize U ^ D = x; generalize U ^ FS V Ls (D * V) = y; lib_nat

/-- **The exponent sum is geometric.** -/
theorem fs_le (V : Nat) : ∀ (Ls : List Layer) (D : Nat), FS V Ls D ≤ D * (V + 1) ^ Ls.length
  | [], D => Nat.le_of_eq (Nat.mul_one D).symm |> Nat.le_trans (Nat.zero_le _)
  | _ :: Ls, D => by
    show D + FS V Ls (D * V) ≤ D * (V + 1) ^ (Ls.length + 1)
    have ih := fs_le V Ls (D * V)
    refine Nat.le_trans (Nat.add_le_add_left ih D) ?_
    have hp : 1 ≤ (V + 1) ^ Ls.length := pow_le_exp' (Nat.le_add_left 1 V) (Nat.zero_le Ls.length)
    have e : D * (V + 1) ^ (Ls.length + 1) = D * (V + 1) ^ Ls.length + D * V * (V + 1) ^ Ls.length := by
      show D * ((V + 1) ^ Ls.length * (V + 1)) = _
      generalize (V + 1) ^ Ls.length = x; lib_nat
    rw [e]
    refine Nat.add_le_add_right ?_ _
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one D).symm) (Nat.mul_le_mul_left D hp)

end LibAccFieldCost31

#print axioms LibAccFieldCost31.fs_mono
#print axioms LibAccFieldCost31.ft_le
#print axioms LibAccFieldCost31.fs_le
