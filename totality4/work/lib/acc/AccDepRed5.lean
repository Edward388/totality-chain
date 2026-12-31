/-
  lib/acc/AccDepRed5.lean — T46 shared library, P vs NP cell 5' (round 1552, Q2d step 5a). The formulas of
  form_of_comp use only MOD M gates: OkL M ps says every formula of a weighted list has moduli at most M (ModLe of
  LibAccModelTr); it is kept by rep, repL, zL, the class tests clsT, scaling, appending, catR, clsK and formsUp, and
  the output formula outF M L o has ModLe M (mod_outF), as acc_sym_modelD (LibAccSatD) asks.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed4
import lib.acc.AccModelTr
namespace LibAccDepRed5
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open LibAccDepGen (Lay)
open LibAccModelTr (ModLe ModLeL)
open LibAccDepRed1 (tt rep resT)
open LibAccDepRed2 (repL zL zsel clsT)
open LibAccDepRed3 (scl catR clsK)
open LibAccDepRed4 (formsUp V0 outF)

def OkL (M : Nat) : List (Nat × AF) → Prop
  | [] => True
  | (_, f) :: ps => ModLe M f ∧ OkL M ps

theorem ok_rep (M : Nat) (f : AF) (hf : ModLe M f) (l : AFL) (hl : ModLeL M l) : ∀ c, ModLeL M (rep c f l)
  | 0 => hl
  | c + 1 => ⟨hf, ok_rep M f hf l hl c⟩

theorem ok_tt (M : Nat) : ModLe M tt := True.intro

theorem ok_repL (M : Nat) : ∀ ps : List (Nat × AF), OkL M ps → ModLeL M (repL M ps)
  | [], _ => True.intro
  | (c, f) :: ps, h => ok_rep M f h.1 (repL M ps) (ok_repL M ps h.2) (LibMod.md M c)

theorem ok_zL (M : Nat) : ∀ ps : List (Nat × AF), OkL M ps → ModLeL M (zL ps)
  | [], _ => True.intro
  | (0, _) :: ps, h => ok_zL M ps h.2
  | (_ + 1, _) :: ps, h => ⟨h.1, ok_zL M ps h.2⟩

theorem ok_clsT (M r : Nat) (b : Bool) (ps : List (Nat × AF)) (h : OkL M ps) : ModLe M (clsT M r b ps) := by
  have hz : ModLe M (zsel ps b) := by
    cases b
    · exact ok_zL M ps h
    · exact ok_zL M ps h
  exact ⟨⟨Nat.le_refl M, ok_rep M tt (ok_tt M) (repL M ps) (ok_repL M ps h) (M - r)⟩, hz, True.intro⟩

theorem ok_scl (M c : Nat) : ∀ ps : List (Nat × AF), OkL M ps → OkL M (scl c ps)
  | [], _ => True.intro
  | (_, _) :: ps, h => ⟨h.1, ok_scl M c ps h.2⟩

theorem ok_app (M : Nat) : ∀ ps qs : List (Nat × AF), OkL M ps → OkL M qs → OkL M (ps ++ qs)
  | [], _, _, hq => hq
  | (_, _) :: ps, qs, hp, hq => ⟨hp.1, ok_app M ps qs hp.2 hq⟩

theorem ok_catR (M : Nat) (W : Nat → Nat) (V : Nat → List (Nat × AF)) (hV : ∀ t, OkL M (V t)) :
    ∀ R, OkL M (catR W V R)
  | 0 => True.intro
  | t + 1 => ok_app M _ _ (ok_catR M W V hV t) (ok_scl M (W t) (V t) (hV t))

theorem ok_clsK (M : Nat) (ps : List (Nat × AF)) (g : Nat → Bool → Nat) (h : OkL M ps) : ∀ k, OkL M (clsK M ps g k)
  | 0 => True.intro
  | r + 1 => ok_app M _ _ (ok_clsK M ps g h r) ⟨ok_clsT M r true ps h, ok_clsT M r false ps h, True.intro⟩

theorem ok_formsUp (M : Nat) : ∀ (L : List (Lay × Nat)) (V : Nat → List (Nat × AF)), (∀ t, OkL M (V t)) →
    ∀ i, OkL M (formsUp M L V i)
  | [], _, hV, i => hV i
  | ((R, w, _), _) :: L, V, hV, i =>
    ok_formsUp M L _ (fun j => ok_clsK M _ _ (ok_catR M (w j) V hV R) M) i

theorem ok_V0 (M t : Nat) : OkL M (V0 t) := ⟨True.intro, True.intro⟩

/-- **mod_outF**: the output formulas of form_of_comp use only MOD M gates. -/
theorem mod_outF (M : Nat) (L : List (Lay × Nat)) (o : Nat) : ModLe M (outF M L o) :=
  ok_zL M _ (ok_formsUp M L V0 (ok_V0 M) o)

end LibAccDepRed5

#print axioms LibAccDepRed5.ok_rep
#print axioms LibAccDepRed5.ok_tt
#print axioms LibAccDepRed5.ok_repL
#print axioms LibAccDepRed5.ok_zL
#print axioms LibAccDepRed5.ok_clsT
#print axioms LibAccDepRed5.ok_scl
#print axioms LibAccDepRed5.ok_app
#print axioms LibAccDepRed5.ok_catR
#print axioms LibAccDepRed5.ok_clsK
#print axioms LibAccDepRed5.ok_formsUp
#print axioms LibAccDepRed5.ok_V0
#print axioms LibAccDepRed5.mod_outF
