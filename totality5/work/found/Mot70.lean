/-
  T333 piece Mot70. found/Mot70 -- over an algebraically closed field, a vanishing resultant gives
  a common root (the converse direction of one-variable elimination).

  Closedness is a hypothesis (closed: a polynomial with a nonzero coefficient of positive degree
  has a root). Let f have length m + 2 and top coefficient /= 0, and u f + v g = 0 with v of
  length m + 1 (Mot68). Take a root r of f. If g(r) = 0, r is a common root. Otherwise evaluating
  at r gives v(r) = 0, so f = (x - r) f_1 and v = (x - r) v_1 (Mot69 root_factor), the identity
  becomes (x - r)(u f_1 + v_1 g) = 0, hence u f_1 + v_1 g = 0 (cancel); f_1 keeps the top
  coefficient and every root of f_1 is a root of f (ev_lin). Descending on the degree (desc), either
  a common root appears or u = 0 and v = 0, which contradicts (u, v) /= 0 (nz_not_zero). Hence
  Res(f, g) = 0 gives a with f(a) = 0 and g(a) = 0 (common_root).
    * ev_lin, len0, one_coef, mul_one_list, lin_nil, nz_not_zero, nz_app_zero, step, ne_of_beq, desc,
      common_root.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot69

namespace Found.Mot70

open DetChain (add_zero' mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal add_congr mul_congr_l mul_congr_r)
open Found.Mot59 (mul_comm')
open Found.Mot61 (ev_add ev_neg ev_scal ev_mul)
open Found.Mot64 (nz)
open Found.Mot65 (mul_eq_zero)
open Found.Mot68 (res_poly)
open Found.Mot69 (lin quot root_factor len_quot2 top_quot cancel lin_mul lin_congr lin_add ev_ext coef_len')

section
variable {R : Type} (F : Fld R)

theorem ev_lin (a r : R) (P : List R) :
    evalU F.toCRing a (lin F.toCRing r P) = F.add (F.neg (F.mul r (evalU F.toCRing a P))) (F.mul a (evalU F.toCRing a P)) := by
  show evalU F.toCRing a (addR F.toCRing (negR F.toCRing (scal F.toCRing r P)) (F.zero :: P)) = _
  rw [ev_add, ev_neg, ev_scal]
  show F.add (F.neg (F.mul r (evalU F.toCRing a P))) (F.add F.zero (F.mul a (evalU F.toCRing a P))) = _
  rw [F.zero_add]

theorem len0 {A : Type} : forall l : List A, l.length = 0 -> l = []
  | [], _ => rfl
  | _ :: _, h => nomatch h

theorem one_coef (l : List R) (hl : l.length = 1) : Ext F.toCRing l [coef F.toCRing l 0] := fun i => by
  cases i with
  | zero => rfl
  | succ j =>
    show coef F.toCRing l (j + 1) = F.zero
    exact coef_len' F.toCRing l (j + 1) (Nat.le_trans (Nat.le_of_eq hl) (Nat.succ_le_succ (Nat.zero_le j)))

theorem mul_one_list (c : R) (u : List R) : Ext F.toCRing (mulR F.toCRing u [c]) (scal F.toCRing c u) :=
  ext_trans F.toCRing _ _ _ (mul_comm' F.toCRing u [c]) (fun i => by
    show coef F.toCRing (addR F.toCRing (scal F.toCRing c u) [F.zero]) i = _
    rw [coef_add]
    have z : coef F.toCRing [F.zero] i = F.zero := by cases i <;> rfl
    rw [z, add_zero'])

theorem lin_nil (r : R) : Ext F.toCRing (lin F.toCRing r []) [] := fun i => by
  show coef F.toCRing [F.zero] i = F.zero
  cases i <;> rfl

theorem nz_not_zero : forall l : List R, nz F l -> Ext F.toCRing l [] -> False
  | [], h, _ => h
  | x :: l, h, e => by
    cases h with
    | inl h1 => exact h1 (e 0)
    | inr h2 => exact nz_not_zero l h2 (fun i => e (i + 1))

theorem nz_app_zero (v : List R) (hv : Ext F.toCRing v []) : forall u : List R, nz F (u ++ v) -> Ext F.toCRing u [] -> False
  | [], h, _ => nz_not_zero F v h hv
  | x :: u, h, e => by
    cases h with
    | inl h1 => exact h1 (e 0)
    | inr h2 => exact nz_app_zero v hv u h2 (fun i => e (i + 1))

/-- One descent step at a root r of f with g(r) /= 0. -/
theorem step (g f u v : List R) (r : R) (hfr : evalU F.toCRing r f = F.zero) (hgr : evalU F.toCRing r g = F.zero -> False)
    (hid : Ext F.toCRing (addR F.toCRing (mulR F.toCRing u f) (mulR F.toCRing v g)) []) :
    Ext F.toCRing v (lin F.toCRing r (quot F.toCRing r v)) /\
      Ext F.toCRing (addR F.toCRing (mulR F.toCRing u (quot F.toCRing r f)) (mulR F.toCRing (quot F.toCRing r v) g)) [] := by
  have e0 := ev_ext F.toCRing r _ _ hid
  rw [ev_add, ev_mul, ev_mul, hfr, mul_zero, F.zero_add] at e0
  have hvr : evalU F.toCRing r v = F.zero := mul_eq_zero F _ _ hgr ((F.mul_comm _ _).trans e0)
  have hf1 := root_factor F.toCRing r f hfr
  have hv1 := root_factor F.toCRing r v hvr
  have E : Ext F.toCRing (addR F.toCRing (mulR F.toCRing u f) (mulR F.toCRing v g))
      (lin F.toCRing r (addR F.toCRing (mulR F.toCRing u (quot F.toCRing r f)) (mulR F.toCRing (quot F.toCRing r v) g))) :=
    ext_trans F.toCRing _ _ _
      (add_congr F.toCRing _ _ _ _
        (ext_trans F.toCRing _ _ _ (mul_congr_r F.toCRing _ _ hf1 u) (lin_mul F.toCRing r u _))
        (ext_trans F.toCRing _ _ _ (mul_congr_l F.toCRing g v _ hv1)
          (ext_trans F.toCRing _ _ _ (mul_comm' F.toCRing _ g)
            (ext_trans F.toCRing _ _ _ (lin_mul F.toCRing r g _) (lin_congr F.toCRing r _ _ (mul_comm' F.toCRing g _))))))
      (ext_symm F.toCRing _ _ (lin_add F.toCRing r _ _))
  exact ⟨hv1, cancel F.toCRing r _ (ext_trans F.toCRing _ _ _ (ext_symm F.toCRing _ _ E) hid)⟩

theorem ne_of_beq (x : R) (e : F.beq x F.zero = false) : x = F.zero -> False := fun h => by
  have t := F.beq_iff_r _ _ h
  rw [e] at t
  nomatch t

/-- Descent on the degree of f. -/
theorem desc (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) (g : List R) :
    forall (m : Nat) (f u v : List R), f.length = m + 2 -> (coef F.toCRing f (m + 1) = F.zero -> False) ->
      v.length = m + 1 -> Ext F.toCRing (addR F.toCRing (mulR F.toCRing u f) (mulR F.toCRing v g)) [] ->
      (Exists fun a => evalU F.toCRing a f = F.zero /\ evalU F.toCRing a g = F.zero) \/
        (Ext F.toCRing u [] /\ Ext F.toCRing v [])
  | 0, f, u, v, hf, hlead, hv, hid => by
    have ⟨r, hr⟩ := closed f 0 hlead
    cases e : F.beq (evalU F.toCRing r g) F.zero with
    | true => exact Or.inl ⟨r, hr, F.beq_iff_l _ _ e⟩
    | false =>
      have ⟨hv1, hid1⟩ := step F g f u v r hr (ne_of_beq F _ e) hid
      have hq1 : (quot F.toCRing r f).length = 1 := len_quot2 F.toCRing r f 1 hf
      have hq0 : quot F.toCRing r v = [] := len0 _ (len_quot2 F.toCRing r v 0 hv)
      have hc : coef F.toCRing (quot F.toCRing r f) 0 = coef F.toCRing f 1 := top_quot F.toCRing r f 0 hf
      rw [hq0] at hid1 hv1
      have hu : Ext F.toCRing u [] := fun i => by
        have t := hid1 i
        rw [coef_add] at t
        have t' : coef F.toCRing (mulR F.toCRing u (quot F.toCRing r f)) i = F.zero := (add_zero' F.toCRing _).symm.trans t
        rw [mul_congr_r F.toCRing _ _ (one_coef F _ hq1) u i, mul_one_list F _ u i, coef_scal, hc] at t'
        exact mul_eq_zero F _ _ hlead t'
      exact Or.inr ⟨hu, ext_trans F.toCRing _ _ _ hv1 (lin_nil F r)⟩
  | m + 1, f, u, v, hf, hlead, hv, hid => by
    have ⟨r, hr⟩ := closed f (m + 1) hlead
    cases e : F.beq (evalU F.toCRing r g) F.zero with
    | true => exact Or.inl ⟨r, hr, F.beq_iff_l _ _ e⟩
    | false =>
      have ⟨hv1, hid1⟩ := step F g f u v r hr (ne_of_beq F _ e) hid
      have hq : (quot F.toCRing r f).length = m + 2 := len_quot2 F.toCRing r f (m + 2) hf
      have hlead1 : coef F.toCRing (quot F.toCRing r f) (m + 1) = F.zero -> False := by
        rw [top_quot F.toCRing r f (m + 1) hf]
        exact hlead
      have hvq : (quot F.toCRing r v).length = m + 1 := len_quot2 F.toCRing r v (m + 1) hv
      cases desc closed g m (quot F.toCRing r f) u (quot F.toCRing r v) hq hlead1 hvq hid1 with
      | inl h =>
        have ⟨a, ha1, ha2⟩ := h
        refine Or.inl ⟨a, ?_, ha2⟩
        rw [ev_ext F.toCRing a _ _ (root_factor F.toCRing r f hr), ev_lin, ha1, mul_zero, DetN.neg_zero', mul_zero, F.zero_add]
      | inr h =>
        exact Or.inr ⟨h.1, ext_trans F.toCRing _ _ _ hv1
          (ext_trans F.toCRing _ _ _ (lin_congr F.toCRing r _ _ h.2) (lin_nil F r))⟩

/-- Over an algebraically closed field, Res(f, g) = 0 gives a common root. -/
theorem common_root (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hlead : coef F.toCRing f (m + 1) = F.zero -> False)
    (hgl : g.length = n + 1) (h : res F.toCRing f g n (n + (m + 1)) = F.zero) :
    Exists fun a => evalU F.toCRing a f = F.zero /\ evalU F.toCRing a g = F.zero := by
  have ⟨u, v, _, hv, hnz, hid⟩ := res_poly F f g n m hf hgl h
  cases desc F closed g m f u v hf hlead hv hid with
  | inl h1 => exact h1
  | inr h2 => exact False.elim (nz_app_zero F v h2.2 u hnz h2.1)

end

end Found.Mot70

#print axioms Found.Mot70.ev_lin
#print axioms Found.Mot70.len0
#print axioms Found.Mot70.one_coef
#print axioms Found.Mot70.mul_one_list
#print axioms Found.Mot70.lin_nil
#print axioms Found.Mot70.nz_not_zero
#print axioms Found.Mot70.nz_app_zero
#print axioms Found.Mot70.step
#print axioms Found.Mot70.ne_of_beq
#print axioms Found.Mot70.desc
#print axioms Found.Mot70.common_root
