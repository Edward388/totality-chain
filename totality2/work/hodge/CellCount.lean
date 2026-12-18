/-
  hodge/CellCount.lean — HC-T3d-10 (counting the cell bounds): over the cells of [0, k]^d the bound of
  hodge/CellTotal sums to
      C(k, d) m^d w + nband m^d (B + B),    with C(k, d) + nband = C(k + d, d),
  where nband is the number of band cells (0 + sum c <= k but not sum c + d <= k); the inner cells are the corners of
  the grid k (hodge/CornerCube) and the low cells are the corners of the grid k + d (hodge/CubeCut).
    len_split        |filter q| = |filter p| + |filter (!p && q)| when p implies q
    band, bsum_bnd   the band test and the sum of the cell bounds
    inner_cnt, band_cnt
    total_cnt        the statement
  Lean 4 core plus hodge/CellTotal, hodge/CubeCut. Proofs by hand.
-/
import hodge.CellTotal
import hodge.CubeCut

namespace CellCount
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff CellTotal CornerCnt

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Splitting a count when p implies q.** -/
theorem len_split {α : Type} (p q : α → Bool) : ∀ l : List α, (∀ x, x ∈ l → p x = true → q x = true) →
    (l.filter q).length = (l.filter p).length + (l.filter (fun x => !p x && q x)).length
  | [], _ => rfl
  | x :: l, h => by
    have ih := len_split p q l (fun y hy => h y (List.Mem.tail _ hy))
    cases hp : p x with
    | true =>
      have hq : q x = true := h x (List.Mem.head _) hp
      rw [filt_t q x l hq, filt_t p x l hp, filt_f (fun x => !p x && q x) x l (by show (!p x && q x) = false; rw [hp]; all_goals rfl)]
      show (l.filter q).length + 1 = (l.filter p).length + 1 + (l.filter (fun x => !p x && q x)).length
      rw [ih]
      exact (Nat.succ_add _ _).symm
    | false =>
      cases hq : q x with
      | true =>
        rw [filt_t q x l hq, filt_f p x l hp, filt_t (fun x => !p x && q x) x l (by show (!p x && q x) = true; rw [hp, hq]; all_goals rfl)]
        show (l.filter q).length + 1 = (l.filter p).length + ((l.filter (fun x => !p x && q x)).length + 1)
        rw [ih]
        all_goals rfl
      | false =>
        rw [filt_f q x l hq, filt_f p x l hp, filt_f (fun x => !p x && q x) x l (by show (!p x && q x) = false; rw [hp, hq]; all_goals rfl)]
        exact ih

/-- The band cells. -/
def band (d k : Nat) (c : List Nat) : Bool := !ind d k c && decide (0 + sumN c ≤ k)

/-- **The sum of the cell bounds.** -/
theorem bsum_bnd (d k m : Nat) (w B : Q) : ∀ l : List (List Nat),
    bsum (bnd d k m w B) l
      = A (M (castN ratR (l.filter (ind d k)).length) (M (castN ratR (m ^ d)) w))
          (M (castN ratR (l.filter (band d k)).length) (M (castN ratR (m ^ d)) (A B B)))
  | [] => by
    show ratR.zero = A (M ratR.zero (M (castN ratR (m ^ d)) w)) (M ratR.zero (M (castN ratR (m ^ d)) (A B B)))
    lib_ring
  | c :: l => by
    have ih := bsum_bnd d k m w B l
    show A (bnd d k m w B c) (bsum (bnd d k m w B) l) = _
    rw [ih]
    unfold bnd
    cases hi : ind d k c with
    | true =>
      rw [filt_t (ind d k) c l hi, filt_f (band d k) c l (by unfold band; rw [hi]; all_goals rfl)]
      show A (M (castN ratR (m ^ d)) w) (A (M (castN ratR (l.filter (ind d k)).length) (M (castN ratR (m ^ d)) w))
          (M (castN ratR (l.filter (band d k)).length) (M (castN ratR (m ^ d)) (A B B))))
        = A (M (A ratR.one (castN ratR (l.filter (ind d k)).length)) (M (castN ratR (m ^ d)) w))
          (M (castN ratR (l.filter (band d k)).length) (M (castN ratR (m ^ d)) (A B B)))
      generalize castN ratR (l.filter (ind d k)).length = a
      generalize castN ratR (l.filter (band d k)).length = b
      generalize castN ratR (m ^ d) = q
      lib_ring
    | false =>
      cases hb : decide (0 + sumN c ≤ k) with
      | true =>
        rw [filt_f (ind d k) c l hi, filt_t (band d k) c l (by unfold band; rw [hi, hb]; all_goals rfl)]
        show A (M (castN ratR (m ^ d)) (A B B)) (A (M (castN ratR (l.filter (ind d k)).length) (M (castN ratR (m ^ d)) w))
            (M (castN ratR (l.filter (band d k)).length) (M (castN ratR (m ^ d)) (A B B))))
          = A (M (castN ratR (l.filter (ind d k)).length) (M (castN ratR (m ^ d)) w))
            (M (A ratR.one (castN ratR (l.filter (band d k)).length)) (M (castN ratR (m ^ d)) (A B B)))
        generalize castN ratR (l.filter (ind d k)).length = a
        generalize castN ratR (l.filter (band d k)).length = b
        generalize castN ratR (m ^ d) = q
        lib_ring
      | false =>
        rw [filt_f (ind d k) c l hi, filt_f (band d k) c l (by unfold band; rw [hi, hb]; all_goals rfl)]
        show A ratR.zero (A (M (castN ratR (l.filter (ind d k)).length) (M (castN ratR (m ^ d)) w))
            (M (castN ratR (l.filter (band d k)).length) (M (castN ratR (m ^ d)) (A B B))))
          = A (M (castN ratR (l.filter (ind d k)).length) (M (castN ratR (m ^ d)) w))
            (M (castN ratR (l.filter (band d k)).length) (M (castN ratR (m ^ d)) (A B B)))
        lib_ring

/-- **The inner cells are the corners of the grid k: C(k, d) of them.** -/
theorem inner_cnt (d k : Nat) : ((cube d (k + 1)).filter (ind d k)).length = bin d k := by
  have e : (cube d (k + 1)).filter (ind d k) = corners d k := (CornerCube.corners_cube d k).symm
  rw [e]
  exact corners_cnt d k

/-- **C(k, d) + nband = C(k + d, d).** -/
theorem band_cnt (d k : Nat) : bin d k + ((cube d (k + 1)).filter (band d k)).length = bin d (k + d) := by
  rw [← inner_cnt d k, ← CubeCut.low_cnt d k]
  exact (len_split (ind d k) (fun c => decide (0 + sumN c ≤ k)) (cube d (k + 1)) (fun c _ hi =>
    dec_t (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans (Nat.le_add_right _ d) (of_dec hi))))).symm

/-- **The grid comparison with the count:** the fine sum minus m^d times the coarse sum is bounded by
    C(k, d) m^d w + nband m^d (B + B), with C(k, d) + nband = C(k + d, d). -/
theorem total_cnt (d k m : Nat) (hm : 0 < m) (F G : List Nat → GQ) (w B : Q) (hB : ratPos.nn B)
    (hw : ∀ c, c ∈ cube d (k + 1) → sumN c + d ≤ k → ∀ j, j ∈ cube d m → GBd (gsub (F (liftC m c j)) (G c)) w)
    (hF : ∀ x, GBd (F x) B) (hG : ∀ x, GBd (G x) B) :
    ∃ nb : Nat, bin d k + nb = bin d (k + d) ∧
      GBd (gsub (gsumL F (corners d (k * m))) (gsc (castN ratR (m ^ d)) (gsumL G (corners d k))))
        (A (M (castN ratR (bin d k)) (M (castN ratR (m ^ d)) w)) (M (castN ratR nb) (M (castN ratR (m ^ d)) (A B B)))) := by
  refine ⟨_, band_cnt d k, ?_⟩
  have t := total_bd d k m hm F G w B hB hw hF hG
  rw [bsum_bnd, inner_cnt] at t
  exact t

end CellCount

#print axioms CellCount.len_split
#print axioms CellCount.bsum_bnd
#print axioms CellCount.inner_cnt
#print axioms CellCount.band_cnt
#print axioms CellCount.total_cnt
