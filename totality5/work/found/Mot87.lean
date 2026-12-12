/-
  T333 piece Mot87. found/Mot87 -- the weak Nullstellensatz for several polynomials in one
  variable: over an algebraically closed field F, if f /= 0, g_0, ..., g_k have no common zero in
  P^1, then 1 lies in the ideal (f, g_0, ..., g_k) of F[x].

  By Mot83/Mot84 the resultant system R(t) in F[t] is not the zero polynomial; among |R| distinct
  points (Mot74 dlist) one has R(t) /= 0 (find_nz, Mot72 roots_zero), so Res(f, h) /= 0 for
  h = g_0 + t g_1 + ... + t^k g_k (Mot78 evR). Then 1 = f A + h B (Mot85 unit_comb, Mot62
  res_ideal), and h lies in the ideal of the g_j (comb_in, step_mk).
    * scal_mul1, step_mk, mk_nil, comb_in, find_nz, null_multi.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot86

namespace Found.Mot87

open DetChain (CRing add_zero')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot57 (coef Ext ext_refl ext_trans ext_symm)
open Found.Mot58 (addR scal mulR coef_add add_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk mk_eq mk_val ext_mk polRing)
open Found.Mot62 (cH X res_ideal)
open Found.Mot72 (roots_zero)
open Found.Mot74 (dlist)
open Found.Mot76 (comb)
open Found.Mot77 (comb_len)
open Found.Mot78 (combK evR)
open Found.Mot83 (proj_multi)
open Found.Mot84 (all_t_iff)
open Found.Mot85 (unit_comb)
open Found.Mot86 (InI in_zero in_head in_tail in_add in_mul)

section
variable {R : Type} (F : Fld R) (Z : ZTest F.toCRing)

theorem scal_mul1 (t : R) (c : List R) : Ext F.toCRing (scal F.toCRing t c) (mulR F.toCRing [t] c) := fun i => by
  show coef F.toCRing (scal F.toCRing t c) i = coef F.toCRing (addR F.toCRing (scal F.toCRing t c) [F.zero]) i
  rw [coef_add]
  have z : coef F.toCRing [F.zero] i = F.zero := by cases i <;> rfl
  rw [z, add_zero']

theorem step_mk (t : R) (g c : List R) :
    mk F.toCRing Z (addR F.toCRing g (scal F.toCRing t c)) =
      (polRing F.toCRing Z).add (mk F.toCRing Z g) ((polRing F.toCRing Z).mul ((cH F.toCRing Z).f t) (mk F.toCRing Z c)) :=
  mk_eq F.toCRing Z _ _ (add_congr F.toCRing _ _ _ _ (ext_symm F.toCRing _ _ (ext_mk F.toCRing Z g))
    (ext_trans F.toCRing _ _ _ (scal_mul1 F t c)
      (ext_trans F.toCRing _ _ _ (mul_congr_l F.toCRing c _ _ (ext_symm F.toCRing _ _ (ext_mk F.toCRing Z [t])))
        (ext_trans F.toCRing _ _ _ (mul_congr_r F.toCRing _ _ (ext_symm F.toCRing _ _ (ext_mk F.toCRing Z c)) _)
          (ext_symm F.toCRing _ _ (ext_mk F.toCRing Z _))))))

theorem mk_nil : mk F.toCRing Z [] = (polRing F.toCRing Z).zero := mk_val F.toCRing Z (polRing F.toCRing Z).zero

theorem comb_in (t : R) : forall gs : List (List R),
    InI (polRing F.toCRing Z) (gs.map (mk F.toCRing Z)) (mk F.toCRing Z (comb F t gs))
  | [] => by
    show InI (polRing F.toCRing Z) [] (mk F.toCRing Z [])
    rw [mk_nil F Z]
    exact in_zero _ []
  | g :: gs => by
    show InI (polRing F.toCRing Z) (mk F.toCRing Z g :: gs.map (mk F.toCRing Z))
      (mk F.toCRing Z (addR F.toCRing g (scal F.toCRing t (comb F t gs))))
    rw [step_mk F Z]
    exact in_add _ _ _ _ (in_head _ _ _) (in_tail _ _ _ _ (in_mul _ _ _ _ (comb_in t gs)))

theorem find_nz (h : List R) : forall L : List R,
    (forall a, a ∈ L -> evalU F.toCRing a h = F.zero) \/ (Exists fun a => evalU F.toCRing a h = F.zero -> False)
  | [] => Or.inl (fun _ ha => nomatch ha)
  | b :: L => by
    cases e : F.beq (evalU F.toCRing b h) F.zero with
    | false => exact Or.inr ⟨b, Found.Mot70.ne_of_beq F _ e⟩
    | true =>
      cases find_nz h L with
      | inl h1 => exact Or.inl (fun a ha => by
          cases ha with
          | head => exact F.beq_iff_l _ _ e
          | tail _ h' => exact h1 a h')
      | inr h2 => exact Or.inr h2

/-- Weak Nullstellensatz, several polynomials in one variable. -/
theorem null_multi (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (n m : Nat) (hf : f.length = m + 2) (hnz : Ext F.toCRing f [] -> False)
    (g : List R) (gs : List (List R)) (hg : g.length = n + 1) (hgs : forall h, h ∈ gs -> h.length = n + 1)
    (hno : forall a, evalU F.toCRing a f = F.zero -> (forall h, h ∈ g :: gs -> evalU F.toCRing a h = F.zero) -> False)
    (hinf : coef F.toCRing f (m + 1) = F.zero -> (forall h, h ∈ g :: gs -> coef F.toCRing h n = F.zero) -> False) :
    InI (polRing F.toCRing Z) (mk F.toCRing Z f :: (g :: gs).map (mk F.toCRing Z)) (polRing F.toCRing Z).one := by
  have hR : Ext F.toCRing (res (polRing F.toCRing Z) (f.map (cH F.toCRing Z).f)
      (combK (polRing F.toCRing Z) (X F.toCRing Z) ((g :: gs).map (fun g => g.map (cH F.toCRing Z).f))) n (n + (m + 1))).1 [] ->
      False := fun E => by
    cases (proj_multi F closed f n m hf hnz g gs hg hgs).mpr ((all_t_iff F Z closed f (g :: gs) n (n + (m + 1))).mpr E) with
    | inl h1 =>
      have ⟨a, ha, hall⟩ := h1
      exact hno a ha hall
    | inr h2 => exact hinf h2.1 h2.2
  have ⟨L, hd, hl⟩ := dlist F closed (res (polRing F.toCRing Z) (f.map (cH F.toCRing Z).f)
      (combK (polRing F.toCRing Z) (X F.toCRing Z) ((g :: gs).map (fun g => g.map (cH F.toCRing Z).f))) n (n + (m + 1))).1.length
  cases find_nz F _ L with
  | inl h1 => exact False.elim (hR (roots_zero F L _ hd (Nat.le_of_eq hl.symm) h1))
  | inr h2 =>
    have ⟨t, ht⟩ := h2
    rw [evR F Z f (g :: gs) n (n + (m + 1)) t] at ht
    have ⟨A, B, e⟩ := res_ideal F.toCRing Z f (comb F t (g :: gs)) n m hf (comb_len F t n g gs hg hgs)
    have ⟨A', B', e'⟩ := unit_comb F Z _ ht f _ A B e
    rw [e', (polRing F.toCRing Z).mul_comm (mk F.toCRing Z f), (polRing F.toCRing Z).mul_comm (mk F.toCRing Z _)]
    exact in_add _ _ _ _ (in_mul _ _ _ _ (in_head _ _ _)) (in_tail _ _ _ _ (in_mul _ _ _ _ (comb_in F Z t (g :: gs))))

end

end Found.Mot87

#print axioms Found.Mot87.scal_mul1
#print axioms Found.Mot87.step_mk
#print axioms Found.Mot87.mk_nil
#print axioms Found.Mot87.comb_in
#print axioms Found.Mot87.find_nz
#print axioms Found.Mot87.null_multi
