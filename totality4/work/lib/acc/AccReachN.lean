/-
  lib/acc/AccReachN.lean — T46 shared library, P vs NP cell 5' (round 1050, depth-d separation: reach sets).
  The structural condition NGood of AccSepL follows from reach sets: RN asks that each unseparated gate reaches (through
  nonzero weights and the lower reach relation Q) at most one input, layer by layer; a nonzero propagated coefficient
  comes from an unseparated gate with a nonzero weight to a lower nonzero coefficient (cn_nz, mg_nz), so Q containing
  the support of C gives NGood (ngood_of). The inputs reach themselves (eb_supp). sepLXR: AccSepLX.sepLX with RN.
    RN (definition); cn_nz, ngood_of, eb_supp, sepLXR
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSepLX
namespace LibAccReachN
set_option autoImplicit false
open LibMod
open LibAccSep3 (dc_nz md6_zero)
open LibAccLayAff (Mg U0 Cn SLay cnt0 mg_nz)
open LibAccSepL (NGood)

/-- structural reach condition: Q over-approximates which inputs each lower gate depends on; each unseparated gate
    reaches at most one input below n, and the next layer's reach is computed from Q. -/
def RN (n r : Nat) : List SLay → (Nat → Nat → Prop) → Prop
  | [], _ => True
  | ((R, w, _), S) :: L, Q =>
    (∀ i, i < cnt0 r L → S i = false → ∀ j j', j < n → j' < n →
      (∃ t, t < R ∧ Nat.beq (md 6 (w i t)) 0 = false ∧ Q t j) →
      (∃ t, t < R ∧ Nat.beq (md 6 (w i t)) 0 = false ∧ Q t j') → j = j') ∧
    RN n r L (fun i j => S i = false ∧ ∃ t, t < R ∧ Nat.beq (md 6 (w i t)) 0 = false ∧ Q t j)

theorem cn_nz (R : Nat) (S : Nat → Bool) (w h : Nat → Nat → Nat) (u0 : Nat → Nat) (C : Nat → Nat → Nat) (i j : Nat)
    (hz : Nat.beq (md 6 (Cn R S w h u0 C i j)) 0 = false) :
    S i = false ∧ Nat.beq (md 6 (Mg R w C i j)) 0 = false := by
  cases e : S i with
  | true =>
    have d0 : Cn R S w h u0 C i j = 0 := by
      show cond (S i) 0 _ = 0; rw [e]; rfl
    rw [d0, md6_zero] at hz
    exact absurd hz (fun q => Bool.noConfusion q)
  | false =>
    have d1 : Cn R S w h u0 C i j = LibAccSep3.dc (Mg R w C i) (LibAccLayAff.fg R w h u0 i) j := by
      show cond (S i) 0 _ = _; rw [e]; rfl
    rw [d1] at hz
    exact ⟨rfl, dc_nz _ _ j hz⟩

/-- **Reach sets give the structural condition.** If Q contains the support of the coefficients C and RN holds,
    then NGood holds. -/
theorem ngood_of (n r : Nat) : ∀ (L : List SLay) (u0 : Nat → Nat) (C : Nat → Nat → Nat) (Q : Nat → Nat → Prop),
    (∀ t j, Nat.beq (md 6 (C t j)) 0 = false → Q t j) → RN n r L Q → NGood n r L u0 C
  | [], _, _, _, _, _ => trivial
  | ((R, w, h), S) :: L, u0, C, Q, hQ, ⟨h1, h2⟩ => by
    have sub : ∀ i j, Nat.beq (md 6 (Mg R w C i j)) 0 = false →
        ∃ t, t < R ∧ Nat.beq (md 6 (w i t)) 0 = false ∧ Q t j := fun i j hz =>
      match mg_nz R w C i j hz with
      | ⟨t, ht, e1, e2⟩ => ⟨t, ht, e1, hQ t j e2⟩
    refine ⟨fun i hi e j j' hj hj' a b => h1 i hi e j j' hj hj' (sub i j a) (sub i j' b), ?_⟩
    exact ngood_of n r L (U0 R w h u0) (Cn R S w h u0 C) _
      (fun i j hz => match cn_nz R S w h u0 C i j hz with
        | ⟨e, m⟩ => ⟨e, sub i j m⟩) h2

/-- the input layer's coefficients e_t are supported on t. -/
theorem eb_supp (t j : Nat) (hz : Nat.beq (md 6 (LibAccDep2OrW.eb t j)) 0 = false) : j = t := by
  cases e : Nat.beq j t with
  | true => exact Nat.eq_of_beq_eq_true e
  | false =>
    have z : LibAccDep2OrW.eb t j = 0 := by show cond (Nat.beq j t) 1 0 = 0; rw [e]; rfl
    rw [z, md6_zero] at hz
    exact absurd hz (fun q => Bool.noConfusion q)

/-- **sepLX with reach sets.** -/
theorem sepLXR (n r : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hR : RN (LibAccDep2Sep.cntS P n) r
      ((((LibAccDep2Sep.cntS P n), (fun t i => ab t (LibAccDep2Sep.selF P n i)), hb), S1) :: L) (fun t j => j = t))
    (hn : 10 * LibAccSepL.FB r ((((LibAccDep2Sep.cntS P n), (fun t i => ab t (LibAccDep2Sep.selF P n i)), hb), S1) :: L)
      + 1 ≤ LibAccDep2Sep.cntS P n)
    (hc : ∀ x, T (md 6 (LibAccDep2Sep.gsum (LibAccDepGen.up (LibAccLayAff.lays L) (fun t => LibAccDep3Red.bv n ab hb t x)) r)) =
      LibAccDavCover.anyT x n) : False :=
  LibAccSepLX.sepLX n r ab hb S1 L T P (ngood_of _ r _ _ _ _ (fun t j hz => eb_supp t j hz) hR) hn hc

end LibAccReachN

#print axioms LibAccReachN.cn_nz
#print axioms LibAccReachN.ngood_of
#print axioms LibAccReachN.eb_supp
#print axioms LibAccReachN.sepLXR
