/-
  T330 piece 1669. found/Pnp1669 -- the segment indices of the two window sources (route (a)-2,
  PNP_MAP note 91 progress 318, completeness step H6a): with hi the segment of the window bottom of
  block w, the last toucher w' of segment hi has segment index hi - 1 or hi, that is hi = segI
  beta_w' + bitN d for a bit d (src_first); the last toucher w'' of segment hi + 1 has segment index
  hi + 1, hi or hi - 1 (src_second). Both come from src_low (Pnp1668) for the lower bound and from
  the touch condition beta < (s + 1) sz with seg_le (Pnp732) for the upper bound; lo_seg turns
  hi sz <= beta + sz into hi <= segI beta + 1.

  lo_seg, touch_lt, src_first, src_second.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1668
import found.Pnp1372
import found.Pnp732

namespace Found.Pnp1669

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1372 (bitN)

theorem lo_seg (sz hi beta : Nat) (h1 : 1 <= sz) (h : hi * sz <= beta + sz) : hi <= segI sz beta + 1 := by
  cases Nat.lt_or_ge (segI sz beta + 1) hi with
  | inr g => exact g
  | inl l =>
    exfalso
    have sp := (segI_spec sz h1 beta).2
    have m : (segI sz beta + 1 + 1) * sz <= hi * sz := Nat.mul_le_mul_right sz l
    have e : (segI sz beta + 1 + 1) * sz = segI sz beta * sz + sz + sz := by
      rw [Nat.succ_mul, Nat.succ_mul]
    rw [e] at m
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right sp sz) (Nat.le_trans m h))

theorem touch_lt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r s m : Nat)
    (h : touchS mw xw p b sz c r s m = true) : beta mw xw p b sz c r m < s * sz + sz := by
  cases e : Nat.ble (s * sz + sz) (beta mw xw p b sz c r m) with
  | false =>
    cases Nat.lt_or_ge (beta mw xw p b sz c r m) (s * sz + sz) with
    | inl l => exact l
    | inr g => rw [Nat.ble_eq_true_of_le g] at e; exact Bool.noConfusion e
  | true =>
    have h' : (!(Nat.ble (s * sz + sz) (beta mw xw p b sz c r m))) = true := h
    rw [e] at h'; exact Bool.noConfusion h'

/-- The source of the window segment: one segment below or the same. -/
theorem src_first (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w w' : Nat)
    (hb : b <= sz) (h1 : 1 <= sz)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w') :
    Exists fun d => segI sz (beta mw xw p b sz c r w') + bitN d = segI sz (beta mw xw p b sz c r w) := by
  have lo := lo_seg sz _ _ h1 (Found.Pnp1668.src_low mw xw p b sz c r _ w w' hb h1 hw (Nat.le_refl _))
  have up := Found.Pnp732.seg_le sz h1 _ _ (touch_lt mw xw p b sz c r _ w' (lastB_some _ w w' hw).2)
  cases Nat.lt_or_ge (segI sz (beta mw xw p b sz c r w')) (segI sz (beta mw xw p b sz c r w)) with
  | inl l => exact ⟨true, Nat.le_antisymm (Nat.succ_le_of_lt l) lo⟩
  | inr g => exact ⟨false, Nat.le_antisymm up g⟩

/-- The source of the next segment: two below, one below or the same as the next segment. -/
theorem src_second (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w w'' : Nat)
    (hb : b <= sz) (h1 : 1 <= sz)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w) + 1)) w = some w'') :
    segI sz (beta mw xw p b sz c r w'') = segI sz (beta mw xw p b sz c r w) + 1 \/
    segI sz (beta mw xw p b sz c r w'') = segI sz (beta mw xw p b sz c r w) \/
    segI sz (beta mw xw p b sz c r w'') + 1 = segI sz (beta mw xw p b sz c r w) := by
  have lo := lo_seg sz _ _ h1 (Found.Pnp1668.src_low mw xw p b sz c r _ w w'' hb h1 hw
    (Nat.mul_le_mul_right sz (Nat.le_succ _)))
  have up := Found.Pnp732.seg_le sz h1 _ _ (touch_lt mw xw p b sz c r _ w'' (lastB_some _ w w'' hw).2)
  cases Nat.lt_or_ge (segI sz (beta mw xw p b sz c r w'')) (segI sz (beta mw xw p b sz c r w)) with
  | inl l => exact Or.inr (Or.inr (Nat.le_antisymm (Nat.succ_le_of_lt l) lo))
  | inr g =>
    cases Nat.lt_or_ge (segI sz (beta mw xw p b sz c r w'')) (segI sz (beta mw xw p b sz c r w) + 1) with
    | inl l2 => exact Or.inr (Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ l2) g))
    | inr g2 => exact Or.inl (Nat.le_antisymm up g2)

end Found.Pnp1669

#print axioms Found.Pnp1669.lo_seg
#print axioms Found.Pnp1669.touch_lt
#print axioms Found.Pnp1669.src_first
#print axioms Found.Pnp1669.src_second
