/-
  T330 piece 1696. found/Pnp1696 -- register blocks of a node layout (route (a)-2, PNP_MAP note 91
  progress 345, completeness step H6s-3): the honest node layout gives each register r a block of
  slots g r inside [off r, off (r + 1)) (skeleton low, high and length cells, the two claim cells, the
  value table cell). blks g j n joins the blocks of registers j, ..., j + n - 1. When each block is an
  ordered layout from off r ending at or before off (r + 1), the join is ordered from off j and ends at
  or before off (j + n) (blks_gap); a slot of a block is a slot of the join (blks_elem).

  blks, blks_gap, blks_elem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1695

namespace Found.Pnp1696

set_option autoImplicit false

open Found.Pnp1679 (Lay ElemD)
open Found.Pnp1681 (GapFrom)

/-- The blocks of registers j, ..., j + n - 1, joined. -/
def blks (g : Nat -> Lay) : Nat -> Nat -> Lay
  | _, 0 => []
  | j, n + 1 => g j ++ blks g (j + 1) n

theorem blks_gap (w : Nat) (off : Nat -> Nat) (g : Nat -> Lay) (hg : forall r, GapFrom (off (r + 1)) w (off r) (g r)) :
    forall (n j M lo : Nat), lo <= off j -> off (j + n) <= M -> GapFrom M w lo (blks g j n)
  | 0, j, M, lo, hl, hM => Nat.le_trans hl hM
  | n + 1, j, M, lo, hl, hM => by
    show GapFrom M w lo (g j ++ blks g (j + 1) n)
    apply Found.Pnp1695.gap_app M (off (j + 1)) w (g j) _ lo
    · exact Found.Pnp1681.gap_alld.weaken (off (j + 1)) w lo (off j) hl (g j) (hg j)
    · apply blks_gap w off g hg n (j + 1) M _ (Nat.le_refl _)
      rw [show j + 1 + n = j + (n + 1) from Nat.succ_add j n |>.trans (Nat.add_succ j n).symm]
      exact hM

theorem blks_elem (g : Nat -> Lay) (d : Prod Nat (Nat -> List Bool)) :
    forall (n j r : Nat), j <= r -> r < j + n -> ElemD d (g r) -> ElemD d (blks g j n)
  | 0, j, r, h1, h2, _ => absurd (Nat.lt_of_lt_of_le h2 (Nat.le_refl _)) (Nat.not_lt_of_le h1)
  | n + 1, j, r, h1, h2, hd => by
    show ElemD d (g j ++ blks g (j + 1) n)
    cases Nat.eq_or_lt_of_le h1 with
    | inl e => rw [<- e] at hd; exact Found.Pnp1695.elemD_app_l d _ _ hd
    | inr l =>
      have h2' : r < j + 1 + n := by rw [Nat.succ_add]; exact h2
      exact Found.Pnp1695.elemD_app_r d _ _ (blks_elem g d n (j + 1) r l h2' hd)

end Found.Pnp1696

#print axioms Found.Pnp1696.blks_gap
#print axioms Found.Pnp1696.blks_elem
