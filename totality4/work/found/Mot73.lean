/-
  T333 piece Mot73. found/Mot73 -- over a field, polynomials form an integral domain: if f g = 0
  then f = 0 or g = 0 (domain), and a nonzero factor cancels (mul_cancel).

  Lowest-coefficient descent on |f| + |g|: if the constant term of f is 0, f = x f' and f g =
  x (f' g) (Mot59 shift_mul); if the constant term of g is 0, g = x g' (Mot69 mul_shift_r);
  otherwise the constant term of f g is f_0 g_0 /= 0.
    * domain, mul_cancel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot72

namespace Found.Mot73

open DetChain (add_zero')
open Found.Mot1 (Fld)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal add_congr neg_congr)
open Found.Mot59 (shift_mul mul_add)
open Found.Mot65 (mul_eq_zero)
open Found.Mot69 (mul_shift_r mul_neg_r)
open Found.Mot70 (ne_of_beq)

section
variable {R : Type} (F : Fld R)

theorem domain : forall (N : Nat) (p q : List R), p.length + q.length <= N ->
    Ext F.toCRing (mulR F.toCRing p q) [] -> Ext F.toCRing p [] \/ Ext F.toCRing q []
  | _, [], _, _, _ => Or.inl (ext_refl F.toCRing [])
  | 0, _ :: _, _, hl, _ => absurd (Nat.le_trans (Nat.le_add_right _ _) hl) (Nat.not_succ_le_zero _)
  | N + 1, a :: p, q, hl, h => by
    have hl' : p.length + q.length <= N :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _).symm) hl)
    cases ea : F.beq a F.zero with
    | true =>
      have e : a = F.zero := F.beq_iff_l _ _ ea
      subst e
      have h1 : Ext F.toCRing (mulR F.toCRing p q) [] := fun i =>
        (ext_trans F.toCRing _ _ _ (ext_symm F.toCRing _ _ (shift_mul F.toCRing p q)) h) (i + 1)
      cases domain N p q hl' h1 with
      | inl hp => exact Or.inl (fun i => by
          cases i with
          | zero => rfl
          | succ j => exact hp j)
      | inr hq => exact Or.inr hq
    | false =>
      have ha := ne_of_beq F a ea
      cases q with
      | nil => exact Or.inr (ext_refl F.toCRing [])
      | cons b q =>
        cases eb : F.beq b F.zero with
        | true =>
          have e : b = F.zero := F.beq_iff_l _ _ eb
          subst e
          have h1 : Ext F.toCRing (mulR F.toCRing (a :: p) q) [] := fun i =>
            (ext_trans F.toCRing _ _ _ (ext_symm F.toCRing _ _ (mul_shift_r F.toCRing (a :: p) q)) h) (i + 1)
          cases domain N (a :: p) q (Nat.le_of_succ_le_succ hl) h1 with
          | inl hp => exact Or.inl hp
          | inr hq => exact Or.inr (fun i => by
              cases i with
              | zero => rfl
              | succ j => exact hq j)
        | false =>
          have t := h 0
          have t' : F.add (F.mul a b) F.zero = F.zero := by
            have u : coef F.toCRing (mulR F.toCRing (a :: p) (b :: q)) 0 =
                F.add (F.mul a (coef F.toCRing (b :: q) 0)) (coef F.toCRing (F.zero :: mulR F.toCRing p (b :: q)) 0) := by
              show coef F.toCRing (addR F.toCRing (scal F.toCRing a (b :: q)) (F.zero :: mulR F.toCRing p (b :: q))) 0 = _
              rw [coef_add, coef_scal]
            exact u.symm.trans t
          rw [add_zero'] at t'
          exact False.elim (ne_of_beq F b eb (mul_eq_zero F a b ha t'))

/-- A nonzero factor cancels: h f = h g and h /= 0 give f = g. -/
theorem mul_cancel (h f g : List R) (hh : Ext F.toCRing h [] -> False)
    (e : Ext F.toCRing (mulR F.toCRing h f) (mulR F.toCRing h g)) : Ext F.toCRing f g := by
  have z : Ext F.toCRing (mulR F.toCRing h (addR F.toCRing f (negR F.toCRing g))) [] :=
    ext_trans F.toCRing _ _ _ (mul_add F.toCRing f (negR F.toCRing g) h)
      (ext_trans F.toCRing _ _ _ (add_congr F.toCRing _ _ _ _ e (mul_neg_r F.toCRing h g)) (fun i => by
        rw [coef_add, Found.Mot58.coef_neg]
        exact F.add_neg _))
  cases domain F _ h _ (Nat.le_refl _) z with
  | inl hz => exact False.elim (hh hz)
  | inr hz =>
    exact fun i => by
      have t := hz i
      rw [coef_add, Found.Mot58.coef_neg] at t
      rw [DetChain.neg_unique F.toCRing _ _ t, DetChain.neg_neg']

end

end Found.Mot73

#print axioms Found.Mot73.domain
#print axioms Found.Mot73.mul_cancel
