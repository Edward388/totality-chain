/-
  lang/KronIrr — irreducibility over ℚ of a monic integer polynomial is decidable (Kronecker; TowerExists step T4,
  number-field route, step K6d). Run lang/KronSearch.searchD f (degZ f − 1). If it finds g', then f = q·(g' ++ [1])
  with both factors monic of positive degree (lang/KronDivZ.divTest_sound, lang/KronQuot.quot_monic). If it finds
  nothing, every factorization into monic integer polynomials has a factor of degree 0, since a factor of degree d
  with 1 ≤ d ≤ degZ f − 1 would have been found (lang/KronComplete.search_complete).
    not_allZ        a monic polynomial is not the zero list
    monic_app       g' ++ [1] is monic of degree |g'|
    le_sub_aux, pos_aux    two inequalities on Nat
    irr_or_split    Monic f ⇒ IrrQ f ∨ f = g h with g, h monic of positive degree
    irr_dec         Monic f ⇒ IrrQ f ∨ ¬ IrrQ f
  Lean 4 core plus lang/KronComplete and lang/KronQuot; proofs by hand, no axioms.
-/
import lang.KronComplete
import lang.KronQuot

namespace KronIrr

open NumField (ZP cf PEq mulZ Monic degZ IrrQ)
open LibPoly (AllZ)
open LibInt (intR)
open ZPDeg (VanAbove)
open ZPDeg2 (monic_top zero_ne_one' deg_of_top)
open KronSearch (searchD search_sound)
open KronComplete (search_complete)
open KronDivZ (divTest_sound)

/-- a monic polynomial is not the zero list. -/
theorem not_allZ (f : ZP) (hf : Monic f) : ¬ AllZ intR f := fun h =>
  have z := KronCast.coef_nil_allZ intR f h (degZ f)
  have t : cf f (degZ f) = 0 := (KronMap.cf_eq f (degZ f)).trans z
  zero_ne_one' (t.symm.trans (monic_top f hf).2)

/-- g' ++ [1] is monic of degree |g'|. -/
theorem monic_app (g' : ZP) : Monic (g' ++ [1]) ∧ degZ (g' ++ [1]) = g'.length :=
  have hv : VanAbove (g' ++ [1]) g'.length := fun j => KronTrunc.cf_app_hi g' 1 j
  have hc : cf (g' ++ [1]) g'.length = 1 := KronTrunc.cf_app_eq g' 1
  ⟨CompY1.monic_of_top _ _ hv hc, deg_of_top _ _ hv (by rw [hc]; exact fun e => zero_ne_one' e.symm)⟩

theorem le_sub_aux (j k : Nat) : k + 1 ≤ (j + 1 + (k + 1)) - 1 := by
  show k + 1 ≤ j + 1 + k
  exact Nat.le_trans (Nat.le_add_left (k + 1) j) (Nat.le_of_eq (by lib_nat))

theorem pos_aux : ∀ (d e n : Nat), d + e = n → 1 ≤ d → d ≤ n - 1 → 1 ≤ e
  | _, _ + 1, _, _, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | 0, 0, _, _, h1, _ => absurd h1 (Nat.not_succ_le_zero 0)
  | c + 1, 0, n, h, _, h2 => by
    have e : c + 1 = n := h
    rw [← e] at h2
    exact absurd h2 (Nat.not_succ_le_self c)

/-- **Kronecker: a monic integer polynomial is irreducible over ℚ or splits into monic factors of positive
  degree**. -/
theorem irr_or_split (f : ZP) (hf : Monic f) : IrrQ f ∨ Exists fun g : ZP => Exists fun h : ZP =>
    Monic g ∧ Monic h ∧ PEq (mulZ g h) f ∧ 1 ≤ degZ g ∧ 1 ≤ degZ h := by
  cases hs : searchD f (degZ f - 1) with
  | none =>
    refine Or.inl (fun g h mg mh e => ?_)
    cases hg : degZ g with
    | zero => exact Or.inl rfl
    | succ k =>
      cases hh : degZ h with
      | zero => exact Or.inr rfl
      | succ j =>
        have dr := (KronQuot.quot_monic f g h hf mh e).2
        rw [hg, hh] at dr
        have le : k + 1 ≤ degZ f - 1 := by
          rw [← dr]
          exact le_sub_aux j k
        match search_complete f g h mg e (not_allZ f hf) (k + 1) hg (Nat.succ_le_succ (Nat.zero_le k)) _ le with
        | ⟨g', hs'⟩ =>
          rw [hs] at hs'
          exact nomatch hs'
  | some g' =>
    match search_sound f _ g' hs with
    | ⟨d, h1, hdm, hl, ht⟩ =>
      have ma := monic_app g'
      have dv := divTest_sound g' f ht
      have qm := KronQuot.quot_monic f _ (g' ++ [1]) hf ma.1 dv
      refine Or.inr ⟨g' ++ [1], (MonicDiv.divM intR g' f).1, ma.1, qm.1,
        fun i => (ZPMod.mul_comm_cf _ _ i).trans (dv i), ?_, ?_⟩
      · rw [ma.2, hl]
        exact h1
      · have s := qm.2
        rw [ma.2, hl] at s
        exact pos_aux d _ _ s h1 hdm

/-- **irreducibility over ℚ is decidable** for monic integer polynomials. -/
theorem irr_dec (f : ZP) (hf : Monic f) : IrrQ f ∨ ¬ IrrQ f :=
  match irr_or_split f hf with
  | Or.inl h => Or.inl h
  | Or.inr ⟨g, h, mg, mh, e, dg, dh⟩ => Or.inr (fun hi =>
    match hi g h mg mh e with
    | Or.inl z => absurd (Nat.le_trans dg (Nat.le_of_eq z)) (Nat.not_succ_le_zero 0)
    | Or.inr z => absurd (Nat.le_trans dh (Nat.le_of_eq z)) (Nat.not_succ_le_zero 0))

end KronIrr

#print axioms KronIrr.not_allZ
#print axioms KronIrr.monic_app
#print axioms KronIrr.le_sub_aux
#print axioms KronIrr.pos_aux
#print axioms KronIrr.irr_or_split
#print axioms KronIrr.irr_dec
