/-
  lib/acc/AccLayAff.lean — T46 shared library, P vs NP cell 5' (round 1047, depth-d separation: the layer invariant).
  CGPT Lemma 15 at any depth as an invariant: if the R lower values are affine in the inputs a mod 6 (constant u0,
  coefficients C), each separated gate's input part vanishes at a and each other gate's coefficient vector Mg has at
  most one nonzero entry, then the layer is affine again with constants U0 and coefficients Cn (lay_step; aff1 and
  lay_aff of AccSep3). Along a list of layers with separated sets (SLay), cst carries constants and coefficients and
  Good collects the conditions; up_aff: the top-layer values are affine. base_aff: the inputs form layer 0
  (coefficients e_t). mg_nz: a nonzero coefficient comes from a nonzero weight to a lower nonzero coefficient.
    Mg, bg, fg, U0, Cn, SLay, lays, cnt0, cst, Good (definitions); lay_step, mg_nz, up_aff, base_aff
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSep3
import lib.acc.AccDep2OrW
namespace LibAccLayAff
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccMod2Affine (sw)
open LibAccDep2Sub (sw_wcongr)
open LibAccDepGen (lay)
open LibAccSep3 (dc aff1 lay_aff sw_z md6_zero gsum_nz nz_l nz_r)

/-- coefficient of input j in the sum of gate i of a layer whose inputs have coefficients C. -/
def Mg (R : Nat) (w C : Nat → Nat → Nat) (i j : Nat) : Nat := gsum (fun t => w i t * C t j) R
/-- constant part of the sum of gate i. -/
def bg (R : Nat) (w : Nat → Nat → Nat) (u0 : Nat → Nat) (i : Nat) : Nat := gsum (fun t => w i t * u0 t) R
/-- output map of gate i as a function of the input-dependent part. -/
def fg (R : Nat) (w h : Nat → Nat → Nat) (u0 : Nat → Nat) (i v : Nat) : Nat := h i (md 6 (bg R w u0 i + v))
/-- new constant parts and new coefficients (separated gates get coefficient 0). -/
def U0 (R : Nat) (w h : Nat → Nat → Nat) (u0 : Nat → Nat) (i : Nat) : Nat := fg R w h u0 i 0
def Cn (R : Nat) (S : Nat → Bool) (w h : Nat → Nat → Nat) (u0 : Nat → Nat) (C : Nat → Nat → Nat) (i j : Nat) : Nat :=
  cond (S i) 0 (dc (Mg R w C i) (fg R w h u0 i) j)

/-- **One layer keeps the affine form.** If the values u of the R lower gates are affine in the inputs a
    (u t = u0 t + sum_j C t j a_j mod 6), every separated gate's input-dependent part vanishes at a, and every
    other gate's coefficient vector has (mod 6) at most one nonzero entry below n, then the layer values are affine
    again, with constant parts U0 and coefficients Cn. -/
theorem lay_step (n R r : Nat) (w h : Nat → Nat → Nat) (S : Nat → Bool) (a : Nat → Bool)
    (u u0 : Nat → Nat) (C : Nat → Nat → Nat)
    (hu : ∀ t, t < R → md 6 (u t) = md 6 (u0 t + sw (C t) a n))
    (hS : ∀ i, i < r → S i = true → md 6 (sw (Mg R w C i) a n) = 0)
    (hN : ∀ i, i < r → S i = false → ∀ j j', j < n → j' < n →
      Nat.beq (md 6 (Mg R w C i j)) 0 = false → Nat.beq (md 6 (Mg R w C i j')) 0 = false → j = j') :
    ∀ i, i < r → md 6 (lay R w h u i) = md 6 (U0 R w h u0 i + sw (Cn R S w h u0 C i) a n) := by
  intro i hi
  have hl := lay_aff n a (w i) u u0 C R hu
  have hv : lay R w h u i = fg R w h u0 i (md 6 (sw (Mg R w C i) a n)) := by
    show h i (md 6 (gsum (fun t => w i t * u t) R)) = _
    rw [hl]
    show h i (md 6 (bg R w u0 i + sw (Mg R w C i) a n)) = h i (md 6 (bg R w u0 i + md 6 (sw (Mg R w C i) a n)))
    rw [md_add_r (by decide : 0 < 6)]
  rw [hv]
  cases e : S i with
  | true =>
    have z : sw (Cn R S w h u0 C i) a n = sw (fun _ => 0) a n :=
      sw_wcongr _ _ a n (fun j _ => by show cond (S i) 0 (dc (Mg R w C i) (fg R w h u0 i) j) = 0; rw [e]; rfl)
    rw [hS i hi e, z, sw_z a n, Nat.add_zero]
    rfl
  | false =>
    have z : sw (Cn R S w h u0 C i) a n = sw (dc (Mg R w C i) (fg R w h u0 i)) a n :=
      sw_wcongr _ _ a n (fun j _ => by show cond (S i) 0 (dc (Mg R w C i) (fg R w h u0 i) j) = _; rw [e]; rfl)
    rw [z]
    exact aff1 (Mg R w C i) (fg R w h u0 i) a n (hN i hi e)

/-- a nonzero coefficient of a layer gate comes from a nonzero weight to a lower gate with a nonzero coefficient. -/
theorem mg_nz (R : Nat) (w C : Nat → Nat → Nat) (i j : Nat) (h : Nat.beq (md 6 (Mg R w C i j)) 0 = false) :
    ∃ t, t < R ∧ Nat.beq (md 6 (w i t)) 0 = false ∧ Nat.beq (md 6 (C t j)) 0 = false :=
  match gsum_nz _ R h with
  | ⟨t, ht, et⟩ => ⟨t, ht, nz_l _ _ et, nz_r _ _ et⟩

/-- a layer together with its separated gates. -/
abbrev SLay := LibAccDepGen.Lay × (Nat → Bool)

def lays : List SLay → List LibAccDepGen.Lay
  | [] => []
  | (l, _) :: L => l :: lays L

/-- number of gates of the lowest layer of the list (the top count r when the list is empty). -/
def cnt0 (r : Nat) : List SLay → Nat
  | [] => r
  | ((R, _, _), _) :: _ => R

/-- constant parts and coefficients after all layers. -/
def cst : List SLay → (Nat → Nat) → (Nat → Nat → Nat) → (Nat → Nat) × (Nat → Nat → Nat)
  | [], u0, C => (u0, C)
  | ((R, w, h), S) :: L, u0, C => cst L (U0 R w h u0) (Cn R S w h u0 C)

/-- the separation conditions at input a, layer by layer. -/
def Good (n r : Nat) (a : Nat → Bool) : List SLay → (Nat → Nat) → (Nat → Nat → Nat) → Prop
  | [], _, _ => True
  | ((R, w, h), S) :: L, u0, C =>
    (∀ i, i < cnt0 r L → S i = true → md 6 (sw (Mg R w C i) a n) = 0) ∧
    (∀ i, i < cnt0 r L → S i = false → ∀ j j', j < n → j' < n →
      Nat.beq (md 6 (Mg R w C i j)) 0 = false → Nat.beq (md 6 (Mg R w C i j')) 0 = false → j = j') ∧
    Good n r a L (U0 R w h u0) (Cn R S w h u0 C)

/-- **Every layer keeps the affine form** (CGPT Lemma 15 at any depth, as an invariant). -/
theorem up_aff (n r : Nat) (a : Nat → Bool) : ∀ (L : List SLay) (u u0 : Nat → Nat) (C : Nat → Nat → Nat),
    (∀ t, t < cnt0 r L → md 6 (u t) = md 6 (u0 t + sw (C t) a n)) → Good n r a L u0 C →
    ∀ i, i < r → md 6 (LibAccDepGen.up (lays L) u i) = md 6 ((cst L u0 C).1 i + sw ((cst L u0 C).2 i) a n)
  | [], _, _, _, hu, _ => hu
  | ((R, w, h), S) :: L, u, u0, C, hu, ⟨hS, hN, hG⟩ =>
    up_aff n r a L (lay R w h u) (U0 R w h u0) (Cn R S w h u0 C)
      (lay_step n R (cnt0 r L) w h S a u u0 C hu hS hN) hG

/-- the inputs as layer 0: value [a_t], constant 0, coefficient vector e_t. -/
theorem base_aff (n : Nat) (a : Nat → Bool) :
    ∀ t, t < n → md 6 (cond (a t) 1 0) = md 6 (0 + sw (LibAccDep2OrW.eb t) a n) := by
  intro t ht
  match Nat.le.dest ht with
  | ⟨d, hd⟩ =>
    rw [← hd, show Nat.succ t + d = t + 1 + d from rfl, LibAccDep2OrW.sw_ge, Nat.zero_add]

end LibAccLayAff

#print axioms LibAccLayAff.lay_step
#print axioms LibAccLayAff.mg_nz
#print axioms LibAccLayAff.up_aff
#print axioms LibAccLayAff.base_aff
