/-
  T330 piece 1697. found/Pnp1697 -- one register block of the honest node layout (route (a)-2, PNP_MAP
  note 91 progress 346, completeness step H6s-4): register r has six slots from o = off r: the skeleton
  low cell (width s) at o, then five cells of width W one after another (skeleton high part and
  length, the two claim cells, the value table cell). six lists them; with these widths and
  o + s + 5 W <= off (r + 1) the block is ordered (six_gap), so blks (Pnp1696) joins all registers;
  each of the six slots is a slot of the block (six_elem).

  six, wle, six_gap, six_elem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1696

namespace Found.Pnp1697

set_option autoImplicit false

open Found.Pnp1679 (Lay ElemD)
open Found.Pnp1681 (GapFrom)

/-- The six slots of register r from o. -/
def six (s W o : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> List Bool) : Lay :=
  [(o, v1), (o + s, v2), (o + s + W, v3), (o + s + W + W, v4), (o + s + W + W + W, v5), (o + s + W + W + W + W, v6)]

theorem wle (a W : Nat) (l : List Bool) (h : l.length = W) : a + l.length <= a + W := by rw [h]; exact Nat.le_refl _

theorem six_gap (s W o M w lo : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> List Bool)
    (h1 : (v1 w).length = s) (h2 : (v2 w).length = W) (h3 : (v3 w).length = W) (h4 : (v4 w).length = W)
    (h5 : (v5 w).length = W) (h6 : (v6 w).length = W) (hl : lo <= o) (hM : o + s + W + W + W + W + W <= M) :
    GapFrom M w lo (six s W o v1 v2 v3 v4 v5 v6) :=
  ⟨hl, wle o s _ h1, wle _ W _ h2, wle _ W _ h3, wle _ W _ h4, wle _ W _ h5,
    Nat.le_trans (wle _ W _ h6) hM⟩

theorem six_elem (s W o : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> List Bool) :
    ElemD (o, v1) (six s W o v1 v2 v3 v4 v5 v6) /\ ElemD (o + s, v2) (six s W o v1 v2 v3 v4 v5 v6) /\
    ElemD (o + s + W, v3) (six s W o v1 v2 v3 v4 v5 v6) /\ ElemD (o + s + W + W, v4) (six s W o v1 v2 v3 v4 v5 v6) /\
    ElemD (o + s + W + W + W, v5) (six s W o v1 v2 v3 v4 v5 v6) /\
    ElemD (o + s + W + W + W + W, v6) (six s W o v1 v2 v3 v4 v5 v6) :=
  ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

end Found.Pnp1697

#print axioms Found.Pnp1697.wle
#print axioms Found.Pnp1697.six_gap
#print axioms Found.Pnp1697.six_elem
