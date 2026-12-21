/-
  lib/acc/AccSatCostB11.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  eleventh piece of the counted build (AccSatCostB): the whole fold, a list of layers (j, G, g) (amplification depth j,
  G gates with polynomials g), each a counted layer of AccSatCostB10. All gate polynomials have at most a ≥ 1 terms and
  width ≤ W. The bounds run along the list: FT (terms), FD (width), FC (count).
    foldC, fold_val      the counted fold; value = the iterated substitution foldV
    fold_le              count ≤ FC Ls t D, terms ≤ FT Ls t D, width ≤ FD Ls D, for r with nT r ≤ t and width ≤ D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB10

namespace LibAccSatCostB11
open LibAccGateI LibAccSubstI LibAccFoldI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9 LibAccSatCostB10

abbrev Layer := Nat × Nat × (Nat → PolI)

/-- the iterated substitution (top layer first). -/
def foldV : List Layer → PolI → PolI
  | [], r => r
  | (j, _, g) :: Ls, r => foldV Ls (substI (fun i => ampI j (g i)) r)

def foldC : List Layer → PolI → PolI × Nat
  | [], r => (r, 0)
  | (j, G, g) :: Ls, r => ((foldC Ls (layC j G g r).1).1, (layC j G g r).2 + (foldC Ls (layC j G g r).1).2)

theorem fold_val : ∀ (Ls : List Layer) (r : PolI), (foldC Ls r).1 = foldV Ls r
  | [], _ => rfl
  | (j, _, g) :: Ls, r => fold_val Ls (substI (fun i => ampI j (g i)) r)

def FD (W : Nat) : List Layer → Nat → Nat
  | [], D => D
  | (j, _, _) :: Ls, D => FD W Ls (D * WA j W)

def FT (a W : Nat) : List Layer → Nat → Nat → Nat
  | [], t, _ => t
  | (j, _, _) :: Ls, t, D => FT a W Ls (t * TA j a ^ D) (D * WA j W)

def FC (a W : Nat) : List Layer → Nat → Nat → Nat
  | [], _, _ => 0
  | (j, G, _) :: Ls, t, D => G * CA j a W + t * (D * TA j a ^ D * (WA j W + 2) + 2 * TA j a ^ D) +
      FC a W Ls (t * TA j a ^ D) (D * WA j W)

/-- the gate polynomials of every layer have at most a terms and width ≤ W. -/
def GatesOK (a W : Nat) : List Layer → Prop
  | [] => True
  | (_, _, g) :: Ls => (∀ i, nT (g i) ≤ a ∧ WdLe W (g i)) ∧ GatesOK a W Ls

/-- **The counted fold.** -/
theorem fold_le (a W : Nat) (ha : 1 ≤ a) : ∀ (Ls : List Layer), GatesOK a W Ls → ∀ (r : PolI) (t D : Nat),
    nT r ≤ t → WdLe D r → (foldC Ls r).2 ≤ FC a W Ls t D ∧ nT (foldV Ls r) ≤ FT a W Ls t D ∧ WdLe (FD W Ls D) (foldV Ls r)
  | [], _, _, _, _, hn, hw => ⟨Nat.zero_le _, hn, hw⟩
  | (j, G, g) :: Ls, ⟨hg, hL⟩, r, t, D, hn, hw => by
    have hl := lay_le j G a W D ha g (fun i => (hg i).1) (fun i => (hg i).2) r hw
    have hn' : nT (layC j G g r).1 ≤ t * TA j a ^ D := Nat.le_trans hl.2.1 (Nat.mul_le_mul_right _ hn)
    have ih := fold_le a W ha Ls hL (layC j G g r).1 (t * TA j a ^ D) (D * WA j W) hn' hl.2.2
    have hc : (layC j G g r).2 ≤ G * CA j a W + t * (D * TA j a ^ D * (WA j W + 2) + 2 * TA j a ^ D) :=
      Nat.le_trans hl.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
    exact ⟨Nat.add_le_add hc ih.1, ih.2.1, ih.2.2⟩

end LibAccSatCostB11

#print axioms LibAccSatCostB11.fold_val
#print axioms LibAccSatCostB11.fold_le
