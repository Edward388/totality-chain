/-
  hodge/CellTotal.lean — HC-T3d-9 (all cells of the grid comparison): summing hodge/CellDiff over the cells c of
  [0, k]^d, the fine Riemann-type sum over the corners of the grid k m minus m^d times the coarse sum over the corners
  of the grid k is bounded componentwise by the sum of the cell bounds
      bnd c = m^d w (inner cells), m^d (B + B) (band cells: 0 + sum c <= k < sum c + d), 0 (outer cells).
    gsc, gsum_const, gsum_sc       scaling and constant sums of complex rationals
    of_dec                         decide p = true gives p
    bnd, cell_bd                   the cell bound
    coarse_total, diff_total       the sums of the cell parts
    total_bd                       the bound of the difference of the two sums
  Lean 4 core plus hodge/CellDiff. Proofs by hand.
-/
import hodge.CellDiff

namespace CellTotal
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- r z for a rational r. -/
def gsc (r : Q) (z : GQ) : GQ := (M r z.1, M r z.2)

/-- **A constant sum.** -/
theorem gsum_const {α : Type} (z : GQ) : ∀ l : List α, gsumL (fun _ => z) l = gsc (castN ratR l.length) z
  | [] => by
    have e1 : M ratR.zero z.1 = ratR.zero := by lib_ring
    have e2 : M ratR.zero z.2 = ratR.zero := by lib_ring
    show gzero = (M ratR.zero z.1, M ratR.zero z.2)
    rw [e1, e2]
    all_goals rfl
  | _ :: l => by
    rw [gsum_cons, gsum_const z l]
    have e1 : A z.1 (M (castN ratR l.length) z.1) = M (A ratR.one (castN ratR l.length)) z.1 := by lib_ring
    have e2 : A z.2 (M (castN ratR l.length) z.2) = M (A ratR.one (castN ratR l.length)) z.2 := by lib_ring
    show (A z.1 (M (castN ratR l.length) z.1), A z.2 (M (castN ratR l.length) z.2))
      = (M (A ratR.one (castN ratR l.length)) z.1, M (A ratR.one (castN ratR l.length)) z.2)
    rw [e1, e2]

/-- **Scaling commutes with sums.** -/
theorem gsum_sc {α : Type} (r : Q) (t : α → GQ) : ∀ l : List α, gsumL (fun c => gsc r (t c)) l = gsc r (gsumL t l)
  | [] => by
    have e : M r ratR.zero = ratR.zero := by lib_ring
    show gzero = (M r ratR.zero, M r ratR.zero)
    rw [e]
    all_goals rfl
  | c :: l => by
    rw [gsum_cons, gsum_cons, gsum_sc r t l]
    generalize gsumL t l = T
    have e1 : A (M r (t c).1) (M r T.1) = M r (A (t c).1 T.1) := by lib_ring
    have e2 : A (M r (t c).2) (M r T.2) = M r (A (t c).2 T.2) := by lib_ring
    show (A (M r (t c).1) (M r T.1), A (M r (t c).2) (M r T.2)) = (M r (A (t c).1 T.1), M r (A (t c).2 T.2))
    rw [e1, e2]

theorem of_dec {p : Prop} [inst : Decidable p] (h : decide p = true) : p := by
  cases inst with
  | isTrue hp => exact hp
  | isFalse _ => exact Bool.noConfusion h

/-- The bound of one cell. -/
def bnd (d k m : Nat) (w B : Q) (c : List Nat) : Q :=
  cond (ind d k c) (M (castN ratR (m ^ d)) w)
    (cond (decide (0 + sumN c ≤ k)) (M (castN ratR (m ^ d)) (A B B)) ratR.zero)

/-- **The bound of one cell.** -/
theorem cell_bd (d k m : Nat) (hm : 0 < m) (F G : List Nat → GQ) (w B : Q) (hB : ratPos.nn B) (c : List Nat)
    (hl : c.length = d) (hw : sumN c + d ≤ k → ∀ j, j ∈ cube d m → GBd (gsub (F (liftC m c j)) (G c)) w)
    (hF : ∀ x, GBd (F x) B) (hG : GBd (G c) B) :
    GBd (gsub (fineC d k m F c) (coarseC d k m G c)) (bnd d k m w B c) := by
  unfold bnd
  cases hi : ind d k c with
  | true =>
    have hs : sumN c + d ≤ k := of_dec hi
    exact cell_in_bd d k m F G w c hl hs (hw hs)
  | false =>
    cases hb : decide (0 + sumN c ≤ k) with
    | true => exact cell_any_bd d k m F G B hB c hF hG
    | false =>
      cases Nat.lt_or_ge k (sumN c) with
      | inl hlt =>
        rw [cell_out_zero d k m hm F G c hl hlt]
        have e : A ratR.zero ratR.zero = ratR.zero := by lib_ring
        have z := gbd_sub gzero gzero ratR.zero ratR.zero (gbd_gzero _ ratPos.nn_zero) (gbd_gzero _ ratPos.nn_zero)
        rw [e] at z
        exact z
      | inr hge => exact Bool.noConfusion (hb.symm.trans (CornerCnt.dec_t (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hge)))

/-- **The coarse parts add up to m^d times the coarse sum.** -/
theorem coarse_total (d k m : Nat) (G : List Nat → GQ) :
    gsumL (coarseC d k m G) (cube d (k + 1)) = gsc (castN ratR (m ^ d)) (gsumL G (corners d k)) := by
  rw [coarse_cube d k G, ← gsum_sc (castN ratR (m ^ d)) (cut (ind d k) G) (cube d (k + 1))]
  exact gsum_congr_mem _ _ (cube d (k + 1)) (fun c _ => by
    show gsumL (fun _ => cut (ind d k) G c) (cube d m) = gsc (castN ratR (m ^ d)) (cut (ind d k) G c)
    rw [gsum_const, cube_len])

/-- **The cell differences add up to the difference of the two sums.** -/
theorem diff_total (d k m : Nat) (hm : 0 < m) (F G : List Nat → GQ) :
    gsumL (fun c => gsub (fineC d k m F c) (coarseC d k m G c)) (cube d (k + 1))
      = gsub (gsumL F (corners d (k * m))) (gsc (castN ratR (m ^ d)) (gsumL G (corners d k))) := by
  rw [gsum_sub (fineC d k m F) (coarseC d k m G) (cube d (k + 1)), coarse_total d k m G, fine_regroup d k m hm F]
  all_goals rfl

/-- **The fine sum minus m^d times the coarse sum is bounded by the sum of the cell bounds.** -/
theorem total_bd (d k m : Nat) (hm : 0 < m) (F G : List Nat → GQ) (w B : Q) (hB : ratPos.nn B)
    (hw : ∀ c, c ∈ cube d (k + 1) → sumN c + d ≤ k → ∀ j, j ∈ cube d m → GBd (gsub (F (liftC m c j)) (G c)) w)
    (hF : ∀ x, GBd (F x) B) (hG : ∀ x, GBd (G x) B) :
    GBd (gsub (gsumL F (corners d (k * m))) (gsc (castN ratR (m ^ d)) (gsumL G (corners d k))))
      (bsum (bnd d k m w B) (cube d (k + 1))) := by
  rw [← diff_total d k m hm F G]
  exact gbd_gsum _ _ (cube d (k + 1)) (fun c hc =>
    cell_bd d k m hm F G w B hB c (cube_mem d (k + 1) c hc).1 (hw c hc) hF (hG c))

end CellTotal

#print axioms CellTotal.gsum_const
#print axioms CellTotal.gsum_sc
#print axioms CellTotal.of_dec
#print axioms CellTotal.cell_bd
#print axioms CellTotal.coarse_total
#print axioms CellTotal.diff_total
#print axioms CellTotal.total_bd
