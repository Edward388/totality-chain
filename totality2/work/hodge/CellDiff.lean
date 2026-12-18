/-
  hodge/CellDiff.lean — HC-T3d-8 (one cell of the grid comparison): for a cell c of [0, k]^d, the difference
  D(c) = sum_j [m c + j a corner of the fine grid] F(m c + j) - sum_j [c a corner of the coarse grid] G(c)
  (j over [0, m)^d) is bounded componentwise:
  inner cells (sum c + d <= k): by m^d w when every |F(m c + j) - G(c)| <= w;
  any cell: by m^d (B + B) when |F|, |G| <= B;
  outer cells (k < sum c): D(c) = 0.
    gbd_neg, gbd_sub, gbd_cut     bounds of negatives, differences and cut-off terms
    coarse_in, coarse_out         the coarse indicator on inner and outer cells
    cell_in_bd, cell_any_bd, cell_out_zero
  Lean 4 core plus hodge/FineSplit and hodge/GBd. Proofs by hand.
-/
import hodge.FineSplit
import hodge.GBd

namespace CellDiff
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem bd_neg (x L : Q) (h : Bd x L) : Bd (N x) L := by
  have e : A L (N (N x)) = A L x := by lib_ring
  exact ⟨by rw [e]; exact h.2, h.1⟩

theorem gbd_neg (z : GQ) (L : Q) (h : GBd z L) : GBd (gneg z) L :=
  ⟨bd_neg _ _ h.1, bd_neg _ _ h.2⟩

theorem gbd_sub (z w : GQ) (L K : Q) (hz : GBd z L) (hw : GBd w K) : GBd (gsub z w) (A L K) :=
  gbd_add _ _ _ _ hz (gbd_neg _ _ hw)

theorem gbd_gzero (B : Q) (hB : ratPos.nn B) : GBd gzero B := by
  have e1 : A B (N ratR.zero) = B := by lib_ring
  have e2 : A B ratR.zero = B := by lib_ring
  have h : Bd ratR.zero B := ⟨by rw [e1]; exact hB, by rw [e2]; exact hB⟩
  exact ⟨h, h⟩

/-- **A cut-off term keeps a nonnegative bound.** -/
theorem gbd_cut {α : Type} (p : α → Bool) (t : α → GQ) (x : α) (B : Q) (hB : ratPos.nn B) (h : GBd (t x) B) :
    GBd (cut p t x) B := by
  cases hp : p x with
  | true => rw [cut_t p t x hp]; exact h
  | false => rw [cut_f p t x hp]; exact gbd_gzero B hB

theorem coarse_in (d k : Nat) (c : List Nat) (hs : sumN c + d ≤ k) : ind d k c = true :=
  CornerCnt.dec_t hs

theorem coarse_out (d k : Nat) (c : List Nat) (hs : k < sumN c) : ind d k c = false :=
  CornerCnt.dec_f (fun h => Nat.lt_irrefl k (Nat.lt_of_lt_of_le hs (Nat.le_trans (Nat.le_add_right _ _) h)))

/-- The fine part of a cell. -/
def fineC (d k m : Nat) (F : List Nat → GQ) (c : List Nat) : GQ :=
  gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m)

/-- The coarse part of a cell, repeated m^d times. -/
def coarseC (d k m : Nat) (G : List Nat → GQ) (c : List Nat) : GQ :=
  gsumL (fun _ => cut (ind d k) G c) (cube d m)

theorem cube_bsum (d m : Nat) (L : Q) : bsum (fun _ => L) (cube d m) = M (castN ratR (m ^ d)) L := by
  rw [bsum_const L (cube d m), cube_len d m]

/-- **Inner cells: the difference is at most m^d w.** -/
theorem cell_in_bd (d k m : Nat) (F G : List Nat → GQ) (w : Q) (c : List Nat) (hl : c.length = d)
    (hs : sumN c + d ≤ k) (hw : ∀ j, j ∈ cube d m → GBd (gsub (F (liftC m c j)) (G c)) w) :
    GBd (gsub (fineC d k m F c) (coarseC d k m G c)) (M (castN ratR (m ^ d)) w) := by
  show GBd (gsub (gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m))
    (gsumL (fun _ => cut (ind d k) G c) (cube d m))) _
  rw [cell_inner d k m F c hl hs, cut_t (ind d k) G c (coarse_in d k c hs),
    ← gsum_sub (fun j => F (liftC m c j)) (fun _ => G c) (cube d m), ← cube_bsum d m w]
  exact gbd_gsum _ (fun _ => w) (cube d m) hw

/-- **Any cell: the difference is at most m^d (B + B).** -/
theorem cell_any_bd (d k m : Nat) (F G : List Nat → GQ) (B : Q) (hB : ratPos.nn B) (c : List Nat)
    (hF : ∀ x, GBd (F x) B) (hG : GBd (G c) B) :
    GBd (gsub (fineC d k m F c) (coarseC d k m G c)) (M (castN ratR (m ^ d)) (A B B)) := by
  show GBd (gsub (gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m))
    (gsumL (fun _ => cut (ind d k) G c) (cube d m))) _
  rw [← gsum_sub (fun j => cut (ind d (k * m)) F (liftC m c j)) (fun _ => cut (ind d k) G c) (cube d m),
    ← cube_bsum d m (A B B)]
  exact gbd_gsum _ (fun _ => A B B) (cube d m) (fun j _ =>
    gbd_sub _ _ _ _ (gbd_cut _ F _ B hB (hF _)) (gbd_cut _ G c B hB hG))

/-- **Outer cells contribute nothing.** -/
theorem cell_out_zero (d k m : Nat) (hm : 0 < m) (F G : List Nat → GQ) (c : List Nat) (hl : c.length = d)
    (hs : k < sumN c) : gsub (fineC d k m F c) (coarseC d k m G c) = gsub gzero gzero := by
  show gsub (gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m))
    (gsumL (fun _ => cut (ind d k) G c) (cube d m)) = _
  rw [cell_outer d k m hm F c hl hs, cut_f (ind d k) G c (coarse_out d k c hs), gsum_zero (cube d m)]

end CellDiff

#print axioms CellDiff.bd_neg
#print axioms CellDiff.gbd_neg
#print axioms CellDiff.gbd_sub
#print axioms CellDiff.gbd_gzero
#print axioms CellDiff.gbd_cut
#print axioms CellDiff.coarse_in
#print axioms CellDiff.coarse_out
#print axioms CellDiff.cube_bsum
#print axioms CellDiff.cell_in_bd
#print axioms CellDiff.cell_any_bd
#print axioms CellDiff.cell_out_zero
