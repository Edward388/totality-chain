/-
  T333 piece Mot82. found/Mot82 -- over an algebraically closed field, the roots of any nonzero
  polynomial (top coefficient possibly 0) lie in a finite list.

  init drops the last coefficient; when that coefficient is 0 the list has the same coefficients
  (ext_init). Descending on the length: if the top coefficient is 0 pass to init (same values,
  Mot69 ev_ext); if it is nonzero and the length is 1 the polynomial is a nonzero constant with no
  roots; otherwise Mot75 roots_in applies (roots_fin).
    * init; len_init, coef_init, ext_init, roots_fin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot81

namespace Found.Mot82

open DetChain (CRing add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext ext_refl ext_trans ext_symm)
open Found.Mot69 (ev_ext coef_len')
open Found.Mot70 (len0 ne_of_beq)
open Found.Mot75 (roots_in)

/-- Drop the last element. -/
def init {A : Type} : List A -> List A
  | [] => []
  | [_] => []
  | a :: b :: l => a :: init (b :: l)

theorem len_init {A : Type} : forall (l : List A) (k : Nat), l.length = k + 1 -> (init l).length = k
  | [], _, h => nomatch h
  | [_], _, h => Nat.succ.inj h
  | _ :: b :: l, k, h => by
    cases k with
    | zero => exact nomatch (Nat.succ.inj h)
    | succ k => exact congrArg Nat.succ (len_init (b :: l) k (Nat.succ.inj h))

section
variable {R : Type} (K : CRing R)

theorem coef_init : forall (l : List R) (i : Nat), i + 1 < l.length -> coef K (init l) i = coef K l i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], _, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, _ => rfl
  | _ :: b :: l, i + 1, h => coef_init (b :: l) i (Nat.lt_of_succ_lt_succ h)

/-- If the last coefficient is 0, dropping it keeps the coefficients. -/
theorem ext_init (l : List R) (k : Nat) (hl : l.length = k + 1) (ht : coef K l k = K.zero) : Ext K l (init l) := fun i => by
  cases Nat.lt_or_ge i k with
  | inl h => exact (coef_init K l i (by rw [hl]; exact Nat.succ_lt_succ h)).symm
  | inr h =>
    have e2 : coef K (init l) i = K.zero := coef_len' K _ _ (by rw [len_init l k hl]; exact h)
    rw [e2]
    cases Nat.lt_or_ge k i with
    | inl h' => exact coef_len' K _ _ (by rw [hl]; exact h')
    | inr h' =>
      have e : i = k := Nat.le_antisymm h' h
      rw [e]
      exact ht

end

section
variable {R : Type} (F : Fld R)

/-- The roots of a nonzero polynomial lie in a finite list. -/
theorem roots_fin (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) :
    forall (k : Nat) (f : List R), f.length = k + 1 -> (Ext F.toCRing f [] -> False) ->
      Exists fun rs : List R => forall a, evalU F.toCRing a f = F.zero -> a ∈ rs
  | 0, f, hl, hnz => by
    cases e : F.beq (coef F.toCRing f 0) F.zero with
    | true =>
      have E := ext_init F.toCRing f 0 hl (F.beq_iff_l _ _ e)
      exact False.elim (hnz (ext_trans F.toCRing _ _ _ E (by
        rw [len0 (init f) (len_init f 0 hl)]
        exact ext_refl F.toCRing [])))
    | false =>
      have ⟨rs, _, hrs⟩ := roots_in F closed 0 f hl (ne_of_beq F _ e)
      exact ⟨rs, hrs⟩
  | k + 1, f, hl, hnz => by
    cases e : F.beq (coef F.toCRing f (k + 1)) F.zero with
    | true =>
      have E := ext_init F.toCRing f (k + 1) hl (F.beq_iff_l _ _ e)
      have ⟨rs, hrs⟩ := roots_fin closed k (init f) (len_init f (k + 1) hl)
        (fun h => hnz (ext_trans F.toCRing _ _ _ E h))
      exact ⟨rs, fun a ha => hrs a ((ev_ext F.toCRing a _ _ E).symm.trans ha)⟩
    | false =>
      have ⟨rs, _, hrs⟩ := roots_in F closed (k + 1) f hl (ne_of_beq F _ e)
      exact ⟨rs, hrs⟩

end

end Found.Mot82

#print axioms Found.Mot82.len_init
#print axioms Found.Mot82.coef_init
#print axioms Found.Mot82.ext_init
#print axioms Found.Mot82.roots_fin
