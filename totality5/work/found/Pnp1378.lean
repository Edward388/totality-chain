/-
  T330 piece 1378. found/Pnp1378 -- completeness of the equality and plus-one checks (route (a)-2,
  step (viii), PNP_MAP note 91 progress 68; for the honest witness): bit lists of the same length
  with the same value are equal (binV_inj), so eqB accepts them (eqB_comp); a list whose value is one
  more at the same length passes incB (incB_comp); together selB accepts every pair whose values
  differ by bitN d at the same length (selB_comp)).

  binV_inj, eqB_comp, incB_comp, selB_comp.
    * binV_inj, incB_comp, selB_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1372

namespace Found.Pnp1378

open Found.Pnp774 (binV)
open Found.Pnp1353 (eqB eqB_refl)
open Found.Pnp1371 (incB)
open Found.Pnp1372 (selB bitN)

theorem dbl_inj (a b : Nat) (h : 2 * a = 2 * b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hl =>
    have t : 2 * a < 2 * b := by
      have u : 2 * (a + 1) <= 2 * b := Nat.mul_le_mul_left 2 hl
      have e : 2 * (a + 1) = 2 * a + 2 := by lib_nat
      rw [e] at u; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) u
    rw [h] at t; exact absurd t (Nat.lt_irrefl _)
  | inr hg =>
    cases Nat.lt_or_ge b a with
    | inl hl =>
      have u : 2 * (b + 1) <= 2 * a := Nat.mul_le_mul_left 2 hl
      have e : 2 * (b + 1) = 2 * b + 2 := by lib_nat
      rw [e, h] at u
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) u) (Nat.lt_irrefl _)
    | inr hg' => exact Nat.le_antisymm hg' hg

theorem odd_ne (a b : Nat) (h : 2 * a + 1 = 2 * b) : False := by
  cases Nat.lt_or_ge a b with
  | inl hl =>
    have u : 2 * (a + 1) <= 2 * b := Nat.mul_le_mul_left 2 hl
    have e : 2 * (a + 1) = 2 * a + 1 + 1 := by lib_nat
    rw [e, <- h] at u; exact Nat.not_succ_le_self _ u
  | inr hg =>
    have u : 2 * b <= 2 * a := Nat.mul_le_mul_left 2 hg
    rw [<- h] at u; exact Nat.not_succ_le_self _ u

theorem binV_inj : forall (l m : List Bool), l.length = m.length -> binV l = binV m -> l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | false :: l, false :: m, h, hv => congrArg (List.cons false) (binV_inj l m (Nat.succ.inj h) (dbl_inj _ _ hv))
  | false :: _, true :: _, _, hv => (odd_ne _ _ hv.symm).elim
  | true :: _, false :: _, _, hv => (odd_ne _ _ hv).elim
  | true :: l, true :: m, h, hv => congrArg (List.cons true) (binV_inj l m (Nat.succ.inj h) (dbl_inj _ _ (Nat.succ.inj hv)))

theorem eqB_comp (l m : List Bool) (h : l.length = m.length) (hv : binV l = binV m) : eqB l m = true := by
  rw [binV_inj l m h hv]; exact eqB_refl m

theorem incB_comp : forall (l m : List Bool), m.length = l.length -> binV m = binV l + 1 -> incB l m = true
  | [], [], _, hv => nomatch hv
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | true :: l, false :: m, h, hv => by
    have hv' : 2 * binV m = 2 * binV l + 1 + 1 := hv
    have e : 2 * binV l + 1 + 1 = 2 * (binV l + 1) := by lib_nat
    rw [e] at hv'
    exact incB_comp l m (Nat.succ.inj h) (dbl_inj _ _ hv')
  | true :: l, true :: m, _, hv => by
    have hv' : 2 * binV m + 1 = 2 * binV l + 1 + 1 := hv
    have e : 2 * binV l + 1 + 1 = 2 * (binV l + 1) := by lib_nat
    rw [e] at hv'; exact (odd_ne _ _ hv').elim
  | false :: l, true :: m, h, hv => by
    have hv' : 2 * binV m + 1 = 2 * binV l + 1 := hv
    exact eqB_comp l m (Nat.succ.inj h).symm (dbl_inj _ _ (Nat.succ.inj hv')).symm
  | false :: _, false :: _, _, hv => by
    have hv' : 2 * _ = 2 * _ + 1 := hv
    exact (odd_ne _ _ hv'.symm).elim

theorem selB_comp (d : Bool) (l m : List Bool) (h : m.length = l.length) (hv : binV m = binV l + bitN d) :
    selB d l m = true := by
  cases d with
  | false => exact eqB_comp l m h.symm hv.symm
  | true => exact incB_comp l m h hv

end Found.Pnp1378

#print axioms Found.Pnp1378.dbl_inj
#print axioms Found.Pnp1378.odd_ne
#print axioms Found.Pnp1378.binV_inj
#print axioms Found.Pnp1378.eqB_comp
#print axioms Found.Pnp1378.incB_comp
#print axioms Found.Pnp1378.selB_comp
