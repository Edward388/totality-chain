/-
  T333 piece Mot98. found/Mot98 -- every nonzero polynomial f in k variables over an algebraically
  closed field has a degree bound D and a direction c with Etop c f D /= 0: after y -> b + c x,
  f becomes a polynomial in x of degree at most D whose x^D coefficient is a nonzero constant
  (the same for every b) -- the core of Noether normalization (norm_exists, norm_sub).

  Descend from a bound (Mot96 td_exists): if the top form is nonzero (exact zero test, Mot89),
  Mot89 nz_point gives c and Mot97 Etop_eval turns it into Etop; if it is zero the bound drops
  (Mot97 td_drop), and at bound 0 the polynomial would be 0 (td_ztop).
    * desc_top, norm_exists, norm_sub.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot97

namespace Found.Mot98

open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef)
open Found.Mot88 (tow evT)
open Found.Mot89 (isZ_exact nz_point)
open Found.Mot93 (DegLe)
open Found.Mot94 (subL)
open Found.Mot95 (TdLe Etop sub_top)
open Found.Mot96 (td_exists)
open Found.Mot97 (topForm Etop_eval td_drop td_ztop)

section
variable {R : Type} (F : Fld R)

theorem desc_top (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (f : (tow F k).T) (hf : f = (tow F k).K.zero -> False) :
    forall D : Nat, TdLe F k f D -> Exists fun D' => Exists fun c : List R =>
      TdLe F k f D' /\ (Etop F k c f D' = F.zero -> False)
  | 0, hd => by
    cases e : (tow F k).Z.isZ (topForm F k f 0) with
    | false =>
      have ⟨c, hc⟩ := nz_point F closed k _ (isZ_exact F k _ e)
      exact ⟨0, c, hd, by rw [Etop_eval]; exact hc⟩
    | true => exact False.elim (hf (td_ztop F k f hd ((tow F k).Z.sound _ e)))
  | D + 1, hd => by
    cases e : (tow F k).Z.isZ (topForm F k f (D + 1)) with
    | false =>
      have ⟨c, hc⟩ := nz_point F closed k _ (isZ_exact F k _ e)
      exact ⟨D + 1, c, hd, by rw [Etop_eval]; exact hc⟩
    | true => exact desc_top closed k f hf D (td_drop F k f D hd ((tow F k).Z.sound _ e))

/-- Every nonzero polynomial has a direction with nonzero top coefficient. -/
theorem norm_exists (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (f : (tow F k).T) (hf : f = (tow F k).K.zero -> False) :
    Exists fun D => Exists fun c : List R => TdLe F k f D /\ (Etop F k c f D = F.zero -> False) := by
  have ⟨D, hd⟩ := td_exists F k f
  exact desc_top F closed k f hf D hd

/-- After y -> b + c x: degree at most D in x, with the same nonzero top coefficient for every b. -/
theorem norm_sub (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (f : (tow F k).T) (hf : f = (tow F k).K.zero -> False) :
    Exists fun D => Exists fun c : List R => Exists fun e : R => (e = F.zero -> False) /\
      forall b : List R, DegLe F.toCRing (subL F k b c f) D /\ coef F.toCRing (subL F k b c f) D = e := by
  have ⟨D, c, hd, hc⟩ := norm_exists F closed k f hf
  exact ⟨D, c, Etop F k c f D, hc, fun b => sub_top F k b c f D hd⟩

end

end Found.Mot98

#print axioms Found.Mot98.desc_top
#print axioms Found.Mot98.norm_exists
#print axioms Found.Mot98.norm_sub
