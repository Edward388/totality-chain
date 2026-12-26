/-
  lib/acc/AccSepL.lean — T46 shared library, P vs NP cell 5' (round 1048, depth-d separation for OR-type targets).
  The forms of all separated gates of all layers plus the top form (FG, FB; cat, lf) do not depend on the input;
  when they all vanish at a, the structural condition NGood gives AccLayAff.Good and a vanishing top form (good_of;
  cat_l, cat_r, lf_sep). AccDavLin.dav_lin then finds a nonzero 0/1 input where all F forms vanish, so the circuit
  value equals its value at 0^n: a layered MOD_6 circuit whose unseparated gates read at most one input cannot compute
  any f separating 0^n from every nonzero input once n >= 10 F + 1 (sepL; F = separated gates + 1).
    cat, lf, FB, FG, NGood, Z (definitions); cat_l, cat_r, lf_sep, good_of, sepL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayAff
import lib.acc.AccSep3D
namespace LibAccSepL
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF sel_spec cnt_lt)
open LibAccDep2Sub (sw_wcongr)
open LibAccSep3 (lay_aff sw_false md6_zero add_sub_l)
open LibAccLayAff (Mg U0 Cn SLay lays cnt0 cst Good up_aff base_aff)

/-- two families of forms side by side. -/
def cat (B1 : Nat) (g1 g2 : Nat → Nat → Nat) (k j : Nat) : Nat := cond (decide (k < B1)) (g1 k j) (g2 (k - B1) j)

/-- the forms of the separated gates of one layer. -/
def lf (m : Nat) (S : Nat → Bool) (R : Nat) (w C : Nat → Nat → Nat) (k j : Nat) : Nat := Mg R w C (selF S m k) j

/-- number of forms: separated gates of all layers plus the top form. -/
def FB (r : Nat) : List SLay → Nat
  | [] => 1
  | ((_, _, _), S) :: L => cntS S (cnt0 r L) + FB r L

/-- the forms (top form: all r top values with weight 1). -/
def FG (r : Nat) : List SLay → (Nat → Nat) → (Nat → Nat → Nat) → Nat → Nat → Nat
  | [], _, C => fun _ j => gsum (fun t => 1 * C t j) r
  | ((R, w, h), S) :: L, u0, C => cat (cntS S (cnt0 r L)) (lf (cnt0 r L) S R w C) (FG r L (U0 R w h u0) (Cn R S w h u0 C))

/-- the structural half of Good: unseparated gates read at most one input. -/
def NGood (n r : Nat) : List SLay → (Nat → Nat) → (Nat → Nat → Nat) → Prop
  | [], _, _ => True
  | ((R, w, h), S) :: L, u0, C =>
    (∀ i, i < cnt0 r L → S i = false → ∀ j j', j < n → j' < n →
      Nat.beq (md 6 (Mg R w C i j)) 0 = false → Nat.beq (md 6 (Mg R w C i j')) 0 = false → j = j') ∧
    NGood n r L (U0 R w h u0) (Cn R S w h u0 C)

def Z (n : Nat) (a : Nat → Bool) (B : Nat) (g : Nat → Nat → Nat) : Prop := ∀ k, k < B → md 6 (sw (fun j => g k j) a n) = 0

theorem cat_l (n : Nat) (a : Nat → Bool) (B1 B2 : Nat) (g1 g2 : Nat → Nat → Nat) (h : Z n a (B1 + B2) (cat B1 g1 g2)) :
    Z n a B1 g1 := by
  intro k hk
  have q := h k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))
  have e : sw (fun j => cat B1 g1 g2 k j) a n = sw (fun j => g1 k j) a n :=
    sw_wcongr _ _ a n (fun j _ => by show cond (decide (k < B1)) (g1 k j) _ = _; rw [decide_eq_true hk]; rfl)
  rw [← e]; exact q

theorem cat_r (n : Nat) (a : Nat → Bool) (B1 B2 : Nat) (g1 g2 : Nat → Nat → Nat) (h : Z n a (B1 + B2) (cat B1 g1 g2)) :
    Z n a B2 g2 := by
  intro k hk
  have q := h (B1 + k) (Nat.add_lt_add_left hk _)
  have e : sw (fun j => cat B1 g1 g2 (B1 + k) j) a n = sw (fun j => g2 k j) a n :=
    sw_wcongr _ _ a n (fun j _ => by
      show cond (decide (B1 + k < B1)) _ (g2 (B1 + k - B1) j) = _
      rw [decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right _ _)), add_sub_l]; rfl)
  rw [← e]; exact q

theorem lf_sep (n : Nat) (a : Nat → Bool) (m : Nat) (S : Nat → Bool) (R : Nat) (w C : Nat → Nat → Nat)
    (h : Z n a (cntS S m) (lf m S R w C)) : ∀ i, i < m → S i = true → md 6 (sw (Mg R w C i) a n) = 0 := by
  intro i hi e
  have q := h (cntS S i) (cnt_lt S i m e hi)
  have eq : sw (fun j => lf m S R w C (cntS S i) j) a n = sw (Mg R w C i) a n :=
    sw_wcongr _ _ a n (fun j _ => by show Mg R w C (selF S m (cntS S i)) j = _; rw [sel_spec S i e m hi])
  rw [← eq]; exact q

/-- vanishing forms and the structural condition give Good and a vanishing top form. -/
theorem good_of (n r : Nat) (a : Nat → Bool) : ∀ (L : List SLay) (u0 : Nat → Nat) (C : Nat → Nat → Nat),
    NGood n r L u0 C → Z n a (FB r L) (FG r L u0 C) →
    Good n r a L u0 C ∧ md 6 (sw (fun j => gsum (fun t => 1 * (cst L u0 C).2 t j) r) a n) = 0
  | [], _, C, _, hz => ⟨trivial, hz 0 (Nat.succ_pos 0)⟩
  | ((R, w, h), S) :: L, u0, C, ⟨hN, hG⟩, hz => by
    have h1 := cat_l n a _ _ _ _ hz
    have h2 := cat_r n a _ _ _ _ hz
    have ih := good_of n r a L (U0 R w h u0) (Cn R S w h u0 C) hG h2
    exact ⟨⟨lf_sep n a _ S R w C h1, hN, ih.1⟩, ih.2⟩

/-- **Separation at any depth (CGPT Lemma 15, OR-type targets).** A layered MOD_6 circuit (layers L with separated
    gate sets, lowest layer reading the n inputs, r top values summed by a MOD_6 top with any output map T) whose
    unseparated gates read at most one input each (NGood) cannot compute any f that separates 0^n from every nonzero
    input once n >= 10 F + 1, F = (number of separated gates) + 1. -/
theorem sepL (n r : Nat) (L : List SLay) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (h0 : cnt0 r L ≤ n)
    (hN : NGood n r L (fun _ => 0) LibAccDep2OrW.eb)
    (hn : 10 * FB r L + 1 ≤ n)
    (hf : ∀ x, (∃ j, j < n ∧ x j = true) → f x ≠ f (fun _ => false))
    (hc : ∀ x, T (md 6 (gsum (LibAccDepGen.up (lays L) (fun t => cond (x t) 1 0)) r)) = f x) : False := by
  obtain ⟨x, hx1, hx0⟩ := LibAccDavLin.dav_lin n (FB r L) (fun l b => FG r L (fun _ => 0) LibAccDep2OrW.eb b l) hn
  have hz : Z n x (FB r L) (FG r L (fun _ => 0) LibAccDep2OrW.eb) := by
    intro k hk
    have q := LibAccTB6Z.allZ6_t _ _ hx0 k hk
    rw [LibAccSep3D.sumG_sw] at q
    exact q
  have hz0 : Z n (fun _ => false) (FB r L) (FG r L (fun _ => 0) LibAccDep2OrW.eb) := by
    intro k _; rw [sw_false]; exact md6_zero
  have g1 := good_of n r x L _ _ hN hz
  have g0 := good_of n r (fun _ => false) L _ _ hN hz0
  have top : ∀ a : Nat → Bool, Good n r a L (fun _ => 0) LibAccDep2OrW.eb →
      md 6 (sw (fun j => gsum (fun t => 1 * (cst L (fun _ => 0) LibAccDep2OrW.eb).2 t j) r) a n) = 0 →
      md 6 (gsum (LibAccDepGen.up (lays L) (fun t => cond (a t) 1 0)) r) =
        md 6 (gsum (fun t => 1 * (cst L (fun _ => 0) LibAccDep2OrW.eb).1 t) r) := by
    intro a hG hT
    have hu := up_aff n r a L (fun t => cond (a t) 1 0) (fun _ => 0) LibAccDep2OrW.eb
      (fun t ht => base_aff n a t (Nat.lt_of_lt_of_le ht h0)) hG
    have e : gsum (LibAccDepGen.up (lays L) (fun t => cond (a t) 1 0)) r =
        gsum (fun t => 1 * LibAccDepGen.up (lays L) (fun t => cond (a t) 1 0) t) r :=
      gsum_congr _ _ r (fun i _ => (Nat.one_mul _).symm)
    rw [e, lay_aff n a (fun _ => 1) _ _ _ r hu, ← md_add_r (by decide : 0 < 6), hT, Nat.add_zero]
  have t1 := top x g1.1 g1.2
  have t0 := top (fun _ => false) g0.1 g0.2
  have h1 := hc x
  have h2 := hc (fun _ => false)
  rw [t1] at h1
  rw [t0] at h2
  exact hf x (LibAccTB6Z.anyT_t x n hx1) (h1.symm.trans h2)

end LibAccSepL

#print axioms LibAccSepL.cat_l
#print axioms LibAccSepL.cat_r
#print axioms LibAccSepL.lf_sep
#print axioms LibAccSepL.good_of
#print axioms LibAccSepL.sepL
