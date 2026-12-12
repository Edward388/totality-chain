/-
  T333 piece Mot80. found/Mot80 -- the resultant without a condition on the top coefficient: over
  an algebraically closed field, Res(f, g) = 0 (f of length m + 2, g of length n + 1) gives either
  a common root or that both top coefficients vanish (the common zero at infinity of the
  homogenised forms in P^1).

  Mot68 gives u f + v g = 0 with (u, v) /= 0, |u| = n, |v| = m + 1. If the top coefficient of f
  is /= 0, Mot70 desc applies. Otherwise, if the top coefficient of g is /= 0, desc applies with
  the roles of (f, u) and (g, v) exchanged (for n >= 1; for n = 0, g is a nonzero constant c and
  c v = 0 forces v = 0, impossible). If both vanish, the second alternative holds (res_cases).
    * const_case, swap_case, res_cases.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot79

namespace Found.Mot80

open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot57 (coef Ext ext_trans ext_symm)
open Found.Mot58 (addR scal mulR coef_scal mul_congr_r)
open Found.Mot60 (comm_add)
open Found.Mot64 (nz)
open Found.Mot65 (mul_eq_zero)
open Found.Mot68 (res_poly)
open Found.Mot70 (desc len0 one_coef mul_one_list nz_not_zero nz_app_zero ne_of_beq)

section
variable {R : Type} (F : Fld R)

/-- n = 0: a nonzero constant g admits no nonzero (u, v) = ([], v) with v g = 0. -/
theorem const_case (f g v : List R) (hg : g.length = 1) (hc : coef F.toCRing g 0 = F.zero -> False)
    (hnz : nz F ([] ++ v)) (hid : Ext F.toCRing (addR F.toCRing (mulR F.toCRing [] f) (mulR F.toCRing v g)) []) : False := by
  have h1 : Ext F.toCRing (scal F.toCRing (coef F.toCRing g 0) v) [] :=
    ext_trans F.toCRing _ _ _ (ext_symm F.toCRing _ _ (mul_one_list F _ v))
      (ext_trans F.toCRing _ _ _ (mul_congr_r F.toCRing _ _ (ext_symm F.toCRing _ _ (one_coef F g hg)) v) hid)
  exact nz_not_zero F v hnz (fun i => by
    have t := h1 i
    rw [coef_scal] at t
    exact mul_eq_zero F _ _ hc t)

/-- Top coefficient of g nonzero: descend on g. -/
theorem swap_case (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g u v : List R) (n : Nat) (hgl : g.length = n + 1) (hc : coef F.toCRing g n = F.zero -> False)
    (hu : u.length = n) (hnz : nz F (u ++ v))
    (hid : Ext F.toCRing (addR F.toCRing (mulR F.toCRing u f) (mulR F.toCRing v g)) []) :
    Exists fun a => evalU F.toCRing a f = F.zero /\ evalU F.toCRing a g = F.zero := by
  cases n with
  | zero =>
    rw [len0 u hu] at hid hnz
    exact False.elim (const_case F f g v hgl hc hnz hid)
  | succ k =>
    have hid' := ext_trans F.toCRing _ _ _ (comm_add F.toCRing _ _) hid
    cases desc F closed f k g v u hgl hc hu hid' with
    | inl h =>
      have ⟨a, h1, h2⟩ := h
      exact ⟨a, h2, h1⟩
    | inr h => exact False.elim (nz_app_zero F v h.1 u hnz h.2)

/-- Res(f, g) = 0: a common root, or both top coefficients vanish. -/
theorem res_cases (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (h : res F.toCRing f g n (n + (m + 1)) = F.zero) :
    (Exists fun a => evalU F.toCRing a f = F.zero /\ evalU F.toCRing a g = F.zero) \/
      (coef F.toCRing f (m + 1) = F.zero /\ coef F.toCRing g n = F.zero) := by
  have ⟨u, v, hu, hv, hnz, hid⟩ := res_poly F f g n m hf hgl h
  cases ef : F.beq (coef F.toCRing f (m + 1)) F.zero with
  | false =>
    cases desc F closed g m f u v hf (ne_of_beq F _ ef) hv hid with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact False.elim (nz_app_zero F v h2.2 u hnz h2.1)
  | true =>
    cases eg : F.beq (coef F.toCRing g n) F.zero with
    | true => exact Or.inr ⟨F.beq_iff_l _ _ ef, F.beq_iff_l _ _ eg⟩
    | false => exact Or.inl (swap_case F closed f g u v n hgl (ne_of_beq F _ eg) hu hnz hid)

end

end Found.Mot80

#print axioms Found.Mot80.const_case
#print axioms Found.Mot80.swap_case
#print axioms Found.Mot80.res_cases
