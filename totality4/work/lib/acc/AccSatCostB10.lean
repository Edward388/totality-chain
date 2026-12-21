/-
  lib/acc/AccSatCostB10.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  tenth piece of the counted build (AccSatCostB): one layer of the fold (AccFold2.foldB2): substitute amplified gate
  polynomials into r. The gate polynomials are amplified once each (|gs| gates, cost ≤ CA j a W each, AccSatCostB9),
  then substI runs with them (AccSatCostB8). Output size and width bounds feed the next layer.
    wd_prodI, wd_substI      WdLe W (Q i) ⇒ WdLe (|ms|·W) (prodI Q ms); r of width ≤ D ⇒ substI of width ≤ D·W
    nT_substI                nT (substI Q r) ≤ nT r · A^D
    layC, lay_val, lay_le    one layer with count ≤ G·CA j a W + nT r·(D·T^D·(V+2) + 2·T^D), T = TA j a, V = WA j W
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB9

namespace LibAccSatCostB10
open LibAccGateI LibAccSubstI LibAccFoldI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9

theorem wd_prodI (Q : Nat → PolI) (W : Nat) (hW : ∀ i, WdLe W (Q i)) : ∀ ms : List Nat, WdLe (ms.length * W) (prodI Q ms)
  | [] => ⟨Nat.zero_le _, trivial⟩
  | i :: ms => by
    show WdLe ((ms.length + 1) * W) (mulI (Q i) (prodI Q ms))
    have e : (ms.length + 1) * W = W + ms.length * W := by generalize ms.length = l; lib_nat
    rw [e]
    exact wd_mulI W _ _ _ (hW i) (wd_prodI Q W hW ms)

theorem wd_substI (Q : Nat → PolI) (W D : Nat) (hW : ∀ i, WdLe W (Q i)) : ∀ r, WdLe D r → WdLe (D * W) (substI Q r)
  | [], _ => trivial
  | (c, ms) :: r, ⟨hl, hr⟩ => wd_app _ _ _
      (wd_scI _ c _ (wd_mono _ _ _ (Nat.mul_le_mul_right W hl) (wd_prodI Q W hW ms))) (wd_substI Q W D hW r hr)

theorem nT_substI (Q : Nat → PolI) (A D : Nat) (hA : 1 ≤ A) (hQ : ∀ i, nT (Q i) ≤ A) :
    ∀ r, WdLe D r → nT (substI Q r) ≤ nT r * A ^ D
  | [], _ => Nat.zero_le _
  | (c, ms) :: r, ⟨hl, hr⟩ => by
    show nT (scI c (prodI Q ms) ++ substI Q r) ≤ (nT r + 1) * A ^ D
    rw [nT_app, nT_scI]
    have h1 : nT (prodI Q ms) ≤ A ^ D := Nat.le_trans (nT_prodI Q A hQ ms) (pow_mono_e hA hl)
    refine Nat.le_trans (Nat.add_le_add h1 (nT_substI Q A D hA hQ r hr)) (Nat.le_of_eq ?_)
    generalize A ^ D = P; generalize nT r = n; lib_nat

/-- the amplification cost of the gates 0 … G−1. -/
def ampAll (j : Nat) (g : Nat → PolI) : Nat → Nat
  | 0 => 0
  | G + 1 => ampAll j g G + (ampC j (g G)).2

theorem ampAll_le (j a W : Nat) (g : Nat → PolI) (hn : ∀ i, nT (g i) ≤ a) (hw : ∀ i, WdLe W (g i)) :
    ∀ G, ampAll j g G ≤ G * CA j a W
  | 0 => Nat.zero_le _
  | G + 1 => by
    show ampAll j g G + (ampC j (g G)).2 ≤ (G + 1) * CA j a W
    refine Nat.le_trans (Nat.add_le_add (ampAll_le j a W g hn hw G) (amp_le a W j (g G) (hn G) (hw G)).2.2)
      (Nat.le_of_eq ?_)
    generalize CA j a W = c; lib_nat

/-- one layer: amplify the G gate polynomials, then substitute. -/
def layC (j G : Nat) (g : Nat → PolI) (r : PolI) : PolI × Nat :=
  (substI (fun i => ampI j (g i)) r, ampAll j g G + (substIC (fun i => ampI j (g i)) r).2)

theorem lay_val (j G : Nat) (g : Nat → PolI) (r : PolI) : (layC j G g r).1 = substI (fun i => ampI j (g i)) r := rfl

theorem pos_TA (a : Nat) (ha : 1 ≤ a) : ∀ j, 1 ≤ TA j a
  | 0 => ha
  | j + 1 => Nat.le_trans (Nat.mul_le_mul (pos_TA a ha j) (pos_TA a ha j)) (Nat.le_add_right _ _)

/-- **One counted layer**, with the size and width of the result. -/
theorem lay_le (j G a W D : Nat) (ha : 1 ≤ a) (g : Nat → PolI) (hn : ∀ i, nT (g i) ≤ a) (hw : ∀ i, WdLe W (g i))
    (r : PolI) (hr : WdLe D r) :
    (layC j G g r).2 ≤ G * CA j a W + nT r * (D * TA j a ^ D * (WA j W + 2) + 2 * TA j a ^ D) ∧
      nT (layC j G g r).1 ≤ nT r * TA j a ^ D ∧ WdLe (D * WA j W) (layC j G g r).1 :=
  have hQn : ∀ i, nT (ampI j (g i)) ≤ TA j a := fun i => (amp_le a W j (g i) (hn i) (hw i)).1
  have hQw : ∀ i, WdLe (WA j W) (ampI j (g i)) := fun i => (amp_le a W j (g i) (hn i) (hw i)).2.1
  ⟨Nat.add_le_add (ampAll_le j a W g hn hw G) (substI_le _ (TA j a) (WA j W) D (pos_TA a ha j) hQn hQw r hr),
   nT_substI _ (TA j a) D (pos_TA a ha j) hQn r hr,
   wd_substI _ (WA j W) D hQw r hr⟩

end LibAccSatCostB10

#print axioms LibAccSatCostB10.wd_prodI
#print axioms LibAccSatCostB10.wd_substI
#print axioms LibAccSatCostB10.nT_substI
#print axioms LibAccSatCostB10.ampAll_le
#print axioms LibAccSatCostB10.lay_val
#print axioms LibAccSatCostB10.pos_TA
#print axioms LibAccSatCostB10.lay_le
