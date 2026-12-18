/-
  T330 piece 1695. found/Pnp1695 -- joining slot layouts (route (a)-2, PNP_MAP note 91 progress 344,
  completeness step H6s-2): an ordered layout A that ends at or before mid, followed by an ordered
  layout B from mid, is an ordered layout (gap_app). sgl lists one slot per register (the claim cells,
  the source list and own value cells, the readout claim cells) for registers j, ..., j + n - 1 at
  off r with values of width s1 spaced by at least s1 (sgl_gap, sgl_elem). With trip (Pnp1694) these
  build the whole honest node layout piece by piece.

  gap_app, sgl, sgl_gap, sgl_elem, elemD_app_l, elemD_app_r.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1694

namespace Found.Pnp1695

set_option autoImplicit false

open Found.Pnp1679 (Lay ElemD)
open Found.Pnp1681 (GapFrom)

theorem gap_app (M mid w : Nat) : forall (A B : Lay) (lo : Nat), GapFrom mid w lo A -> GapFrom M w mid B ->
    GapFrom M w lo (A ++ B)
  | [], B, lo, ha, hb => Found.Pnp1681.gap_alld.weaken M w lo mid ha B hb
  | _ :: A, B, _, ha, hb => ⟨ha.1, gap_app M mid w A B _ ha.2 hb⟩

/-- One slot per register j, ..., j + n - 1. -/
def sgl (off : Nat -> Nat) (f : Nat -> Nat -> List Bool) : Nat -> Nat -> Lay
  | _, 0 => []
  | j, n + 1 => (off j, f j) :: sgl off f (j + 1) n

theorem sgl_gap (M w : Nat) (off : Nat -> Nat) (s1 : Nat) (f : Nat -> Nat -> List Bool)
    (h1 : forall r, (f r w).length = s1) (hsp : forall r, off r + s1 <= off (r + 1)) :
    forall (n j lo : Nat), lo <= off j -> off (j + n) <= M -> GapFrom M w lo (sgl off f j n)
  | 0, j, lo, hl, hM => Nat.le_trans hl hM
  | n + 1, j, lo, hl, hM => by
    refine ⟨hl, ?_⟩
    show GapFrom M w (off j + (f j w).length) (sgl off f (j + 1) n)
    rw [h1 j]
    apply sgl_gap M w off s1 f h1 hsp n (j + 1) _ (hsp j)
    rw [show j + 1 + n = j + (n + 1) from Nat.succ_add j n |>.trans (Nat.add_succ j n).symm]
    exact hM

theorem sgl_elem (off : Nat -> Nat) (f : Nat -> Nat -> List Bool) :
    forall (n j r : Nat), j <= r -> r < j + n -> ElemD (off r, f r) (sgl off f j n)
  | 0, j, r, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 (Nat.le_refl _)) (Nat.not_lt_of_le h1)
  | n + 1, j, r, h1, h2 => by
    cases Nat.eq_or_lt_of_le h1 with
    | inl e => rw [<- e]; exact Or.inl rfl
    | inr l =>
      have h2' : r < j + 1 + n := by rw [Nat.succ_add]; exact h2
      exact Or.inr (sgl_elem off f n (j + 1) r l h2')

theorem elemD_app_l (d : Prod Nat (Nat -> List Bool)) : forall (A B : Lay), ElemD d A -> ElemD d (A ++ B)
  | [], _, h => nomatch h
  | _ :: A, B, h => match h with
    | Or.inl e => Or.inl e
    | Or.inr h' => Or.inr (elemD_app_l d A B h')

theorem elemD_app_r (d : Prod Nat (Nat -> List Bool)) : forall (A B : Lay), ElemD d B -> ElemD d (A ++ B)
  | [], _, h => h
  | _ :: A, B, h => Or.inr (elemD_app_r d A B h)

end Found.Pnp1695

#print axioms Found.Pnp1695.gap_app
#print axioms Found.Pnp1695.sgl_gap
#print axioms Found.Pnp1695.sgl_elem
#print axioms Found.Pnp1695.elemD_app_l
#print axioms Found.Pnp1695.elemD_app_r
