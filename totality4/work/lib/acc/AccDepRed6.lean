/-
  lib/acc/AccDepRed6.lean — T46 shared library, P vs NP cell 5' (round 1553, Q2d step 5b). Depth of the formulas of
  form_of_comp: DpL d ps says every formula of a weighted list has depth at most d. A class test over such a list has
  depth at most d + 3 (dp_clsT), so each circuit layer adds at most 3 (dp_formsUp), and the output formula of a
  circuit with len L layers has depth at most 3 len L + 1 (dp_outF).
  Reuses max_le (AccEwAF4). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed5
namespace LibAccDepRed6
set_option autoImplicit false
open Found.Pnp815 (AF AFL dpA dpL)
open LibAccDepGen (Lay)
open LibAccW5Split (len)
open LibAccDepRed1 (tt rep resT)
open LibAccDepRed2 (repL zL zsel clsT)
open LibAccDepRed3 (scl catR clsK)
open LibAccDepRed4 (formsUp V0 outF)

/-- every formula of l has depth at most d. -/
def DA (d : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => dpA f ≤ d ∧ DA d l

theorem dpL_le (d : Nat) : ∀ l : AFL, DA d l → dpL l ≤ d
  | .nil, _ => Nat.zero_le d
  | .cons _ l, h => LibAccEwAF4.max_le _ _ d h.1 (dpL_le d l h.2)

def DpL (d : Nat) : List (Nat × AF) → Prop
  | [] => True
  | (_, f) :: ps => dpA f ≤ d ∧ DpL d ps

theorem da_rep (d : Nat) (f : AF) (hf : dpA f ≤ d) (l : AFL) (hl : DA d l) : ∀ c, DA d (rep c f l)
  | 0 => hl
  | c + 1 => ⟨hf, da_rep d f hf l hl c⟩

theorem da_repL (M d : Nat) : ∀ ps : List (Nat × AF), DpL d ps → DA d (repL M ps)
  | [], _ => True.intro
  | (_, f) :: ps, h => da_rep d f h.1 _ (da_repL M d ps h.2) _

theorem da_zL (d : Nat) : ∀ ps : List (Nat × AF), DpL d ps → DA d (zL ps)
  | [], _ => True.intro
  | (0, _) :: ps, h => da_zL d ps h.2
  | (_ + 1, _) :: ps, h => ⟨h.1, da_zL d ps h.2⟩

theorem da_mono (d e : Nat) (hde : d ≤ e) : ∀ l : AFL, DA d l → DA e l
  | .nil, _ => True.intro
  | .cons _ l, h => ⟨Nat.le_trans h.1 hde, da_mono d e hde l h.2⟩

theorem dp_resT (M r d : Nat) (ps : List (Nat × AF)) (h : DpL d ps) : dpA (resT M r (repL M ps)) ≤ d + 2 := by
  show dpL (rep (M - r) tt (repL M ps)) + 1 ≤ d + 2
  have h1 : DA (d + 1) (rep (M - r) tt (repL M ps)) :=
    da_rep (d + 1) tt (Nat.succ_le_succ (Nat.zero_le d)) _ (da_mono d (d + 1) (Nat.le_succ d) _ (da_repL M d ps h)) _
  exact Nat.succ_le_succ (dpL_le (d + 1) _ h1)

theorem dp_zsel (d : Nat) (ps : List (Nat × AF)) (h : DpL d ps) (b : Bool) : dpA (zsel ps b) ≤ d + 1 := by
  cases b
  · show dpL (zL ps) + 1 ≤ d + 1
    exact Nat.succ_le_succ (dpL_le d _ (da_zL d ps h))
  · show dpL (zL ps) + 1 ≤ d + 1
    exact Nat.succ_le_succ (dpL_le d _ (da_zL d ps h))

/-- **dp_clsT**: a class test adds at most 3 to the depth. -/
theorem dp_clsT (M r d : Nat) (b : Bool) (ps : List (Nat × AF)) (h : DpL d ps) : dpA (clsT M r b ps) ≤ d + 3 := by
  show dpL (.cons (resT M r (repL M ps)) (.cons (zsel ps b) .nil)) + 1 ≤ d + 3
  refine Nat.succ_le_succ (LibAccEwAF4.max_le _ _ _ (dp_resT M r d ps h) (LibAccEwAF4.max_le _ _ _ (Nat.le_trans (dp_zsel d ps h b)
    (Nat.le_succ _)) (Nat.zero_le _)))

theorem dp_scl (d c : Nat) : ∀ ps : List (Nat × AF), DpL d ps → DpL d (scl c ps)
  | [], _ => True.intro
  | (_, _) :: ps, h => ⟨h.1, dp_scl d c ps h.2⟩

theorem dp_app (d : Nat) : ∀ ps qs : List (Nat × AF), DpL d ps → DpL d qs → DpL d (ps ++ qs)
  | [], _, _, hq => hq
  | (_, _) :: ps, qs, hp, hq => ⟨hp.1, dp_app d ps qs hp.2 hq⟩

theorem dp_catR (d : Nat) (W : Nat → Nat) (V : Nat → List (Nat × AF)) (hV : ∀ t, DpL d (V t)) :
    ∀ R, DpL d (catR W V R)
  | 0 => True.intro
  | t + 1 => dp_app d _ _ (dp_catR d W V hV t) (dp_scl d (W t) (V t) (hV t))

theorem dp_clsK (M d : Nat) (ps : List (Nat × AF)) (g : Nat → Bool → Nat) (h : DpL d ps) :
    ∀ k, DpL (d + 3) (clsK M ps g k)
  | 0 => True.intro
  | r + 1 => dp_app (d + 3) _ _ (dp_clsK M d ps g h r) ⟨dp_clsT M r d true ps h, dp_clsT M r d false ps h, True.intro⟩

/-- **dp_formsUp**: each layer adds at most 3 to the depth. -/
theorem dp_formsUp (M : Nat) : ∀ (L : List (Lay × Nat)) (d : Nat) (V : Nat → List (Nat × AF)), (∀ t, DpL d (V t)) →
    ∀ i, DpL (d + 3 * len L) (formsUp M L V i)
  | [], d, _, hV, i => hV i
  | ((R, w, _), _) :: L, d, V, hV, i => by
    have e : d + 3 * (len L + 1) = d + 3 + 3 * len L := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_right_comm, Nat.add_assoc]
    show DpL (d + 3 * (len L + 1)) _
    rw [e]
    exact dp_formsUp M L (d + 3) _ (fun j => dp_clsK M d _ _ (dp_catR d (w j) V hV R) M) i

theorem dp_V0 (t : Nat) : DpL 0 (V0 t) := ⟨Nat.le_refl 0, True.intro⟩

/-- **dp_outF**: the output formula of a circuit with len L layers has depth at most 3 len L + 1. -/
theorem dp_outF (M : Nat) (L : List (Lay × Nat)) (o : Nat) : dpA (outF M L o) ≤ 3 * len L + 1 := by
  show dpL (zL (formsUp M L V0 o)) + 1 ≤ 3 * len L + 1
  have h := dp_formsUp M L 0 V0 dp_V0 o
  rw [Nat.zero_add] at h
  exact Nat.succ_le_succ (dpL_le _ _ (da_zL _ _ h))

end LibAccDepRed6

#print axioms LibAccDepRed6.dpL_le
#print axioms LibAccDepRed6.da_rep
#print axioms LibAccDepRed6.da_repL
#print axioms LibAccDepRed6.da_zL
#print axioms LibAccDepRed6.da_mono
#print axioms LibAccDepRed6.dp_resT
#print axioms LibAccDepRed6.dp_zsel
#print axioms LibAccDepRed6.dp_clsT
#print axioms LibAccDepRed6.dp_scl
#print axioms LibAccDepRed6.dp_app
#print axioms LibAccDepRed6.dp_catR
#print axioms LibAccDepRed6.dp_clsK
#print axioms LibAccDepRed6.dp_formsUp
#print axioms LibAccDepRed6.dp_V0
#print axioms LibAccDepRed6.dp_outF
