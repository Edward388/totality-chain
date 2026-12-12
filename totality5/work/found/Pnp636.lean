/-
  T330 piece 636. found/Pnp636 -- enough fuel for the tree loop (route W, algorithmic side: the
  fuel of Pnp635 does not matter once it reaches every leaf).

  FinT m x says that fuel m reaches every leaf below x: x is a leaf, or every child has FinT with
  m - 1. Then more fuel changes nothing: FinT m x gives FinT (m + j) x (fin_mono), and the value,
  the node count and the leaf count with fuel m + j are those with fuel m (tv_stab, nd_stab,
  lv_stab). A list of children with a common fuel bound can be joined by maxima (fin_maxL).
    * AllL, FinT;
    * e1, allL_mono, fin_mono, tvL_congr, tv_stab, nd_stab, lv_stab, le_ex, fin_le, mxN, mx_l, mx_r, fin_maxL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp635

namespace Found.Pnp636

open Found.Pnp635 (tvL tv nd lvG)

def AllL {α : Type} (P : α -> Prop) : List α -> Prop
  | [] => True
  | y :: ys => P y /\ AllL P ys

def FinT {α : Type} (lf : α -> Bool) (kids : α -> List α) : Nat -> α -> Prop
  | 0, _ => False
  | m + 1, x => match lf x with
    | true => True
    | false => AllL (fun y => FinT lf kids m y) (kids x)

theorem e1 (m j : Nat) : m + 1 + j = m + j + 1 := by lib_nat

theorem allL_mono {α : Type} (P Q : α -> Prop) (h : forall y, P y -> Q y) : forall ys : List α, AllL P ys -> AllL Q ys
  | [], _ => True.intro
  | y :: ys, hp => ⟨h y hp.1, allL_mono P Q h ys hp.2⟩

theorem fin_mono {α : Type} (lf : α -> Bool) (kids : α -> List α) :
    forall (m : Nat) (x : α), FinT lf kids m x -> forall j, FinT lf kids (m + j) x
  | 0, _, h, _ => nomatch h
  | m + 1, x, h, j => by
    rw [e1]
    show (match lf x with | true => True | false => AllL (fun y => FinT lf kids (m + j) y) (kids x))
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    cases e : lf x with
    | true => exact True.intro
    | false =>
      rw [e] at h'
      exact allL_mono _ _ (fun y hy => fin_mono lf kids m y hy j) (kids x) h'

theorem tvL_congr {α : Type} (c c' : α -> Nat) : forall ys : List α, AllL (fun y => c y = c' y) ys -> tvL c ys = tvL c' ys
  | [], _ => rfl
  | y :: ys, h => by
    show c y + tvL c ys = c' y + tvL c' ys
    rw [h.1, tvL_congr c c' ys h.2]

theorem tv_stab {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) :
    forall (m : Nat) (x : α), FinT lf kids m x -> forall j, tv lf v kids (m + j) x = tv lf v kids m x
  | 0, _, h, _ => nomatch h
  | m + 1, x, h, j => by
    rw [e1]
    show (match lf x with | true => v x | false => tvL (tv lf v kids (m + j)) (kids x)) =
      (match lf x with | true => v x | false => tvL (tv lf v kids m) (kids x))
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    cases e : lf x with
    | true => rfl
    | false =>
      rw [e] at h'
      exact tvL_congr _ _ (kids x) (allL_mono _ _ (fun y hy => tv_stab lf v kids m y hy j) (kids x) h')

theorem nd_stab {α : Type} (lf : α -> Bool) (kids : α -> List α) :
    forall (m : Nat) (x : α), FinT lf kids m x -> forall j, nd lf kids (m + j) x = nd lf kids m x
  | 0, _, h, _ => nomatch h
  | m + 1, x, h, j => by
    rw [e1]
    show (match lf x with | true => 1 | false => 1 + tvL (nd lf kids (m + j)) (kids x)) =
      (match lf x with | true => 1 | false => 1 + tvL (nd lf kids m) (kids x))
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    cases e : lf x with
    | true => rfl
    | false =>
      rw [e] at h'
      show 1 + tvL (nd lf kids (m + j)) (kids x) = 1 + tvL (nd lf kids m) (kids x)
      rw [tvL_congr _ _ (kids x) (allL_mono _ _ (fun y hy => nd_stab lf kids m y hy j) (kids x) h')]

theorem lv_stab {α : Type} (lf : α -> Bool) (kids : α -> List α) :
    forall (m : Nat) (x : α), FinT lf kids m x -> forall j, lvG lf kids (m + j) x = lvG lf kids m x
  | 0, _, h, _ => nomatch h
  | m + 1, x, h, j => by
    rw [e1]
    show (match lf x with | true => 1 | false => tvL (lvG lf kids (m + j)) (kids x)) =
      (match lf x with | true => 1 | false => tvL (lvG lf kids m) (kids x))
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    cases e : lf x with
    | true => rfl
    | false =>
      rw [e] at h'
      exact tvL_congr _ _ (kids x) (allL_mono _ _ (fun y hy => lv_stab lf kids m y hy j) (kids x) h')

theorem le_ex {K m : Nat} (h : K <= m) : Exists fun j => m = K + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    have ⟨j, e⟩ := ih
    exact ⟨j + 1, congrArg Nat.succ e⟩

theorem fin_le {α : Type} (lf : α -> Bool) (kids : α -> List α) (m m' : Nat) (x : α) (h : FinT lf kids m x)
    (hm : m <= m') : FinT lf kids m' x := by
  have ⟨j, e⟩ := le_ex hm
  rw [e]
  exact fin_mono lf kids m x h j

def mxN (a b : Nat) : Nat := match Nat.ble a b with
  | true => b
  | false => a

theorem mx_l (a b : Nat) : a <= mxN a b := by
  show a <= (match Nat.ble a b with | true => b | false => a)
  cases e : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true e
  | false => exact Nat.le_refl a

theorem mx_r (a b : Nat) : b <= mxN a b := by
  show b <= (match Nat.ble a b with | true => b | false => a)
  cases e : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.lt_or_ge a b with
    | inl h =>
      have h2 := Nat.ble_eq_true_of_le (Nat.le_of_lt h)
      rw [e] at h2
      cases h2
    | inr h => exact h

/-- Children with fuel bounds have a common fuel bound. -/
theorem fin_maxL {α : Type} (lf : α -> Bool) (kids : α -> List α) :
    forall ys : List α, AllL (fun y => Exists fun m => FinT lf kids m y) ys ->
      Exists fun m => AllL (fun y => FinT lf kids m y) ys
  | [], _ => ⟨0, True.intro⟩
  | y :: ys, h => by
    have ⟨m1, h1⟩ := h.1
    have ⟨m2, h2⟩ := fin_maxL lf kids ys h.2
    refine ⟨mxN m1 m2, fin_le lf kids m1 _ y h1 (mx_l m1 m2), ?_⟩
    exact allL_mono _ _ (fun z hz => fin_le lf kids m2 _ z hz (mx_r m1 m2)) ys h2

end Found.Pnp636

#print axioms Found.Pnp636.e1
#print axioms Found.Pnp636.allL_mono
#print axioms Found.Pnp636.fin_mono
#print axioms Found.Pnp636.tvL_congr
#print axioms Found.Pnp636.tv_stab
#print axioms Found.Pnp636.nd_stab
#print axioms Found.Pnp636.lv_stab
#print axioms Found.Pnp636.le_ex
#print axioms Found.Pnp636.fin_le
#print axioms Found.Pnp636.mx_l
#print axioms Found.Pnp636.mx_r
#print axioms Found.Pnp636.fin_maxL
