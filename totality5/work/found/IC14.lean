/-
  T153 ((infinity,1)-categories), part 14. found/IC14 — sections of maps
  with the boundary lifting property, II: invariance and degeneracies.
  The candidate section secS takes equivalent simplices to the same value;
  every value is the pullback of the value at the chosen non-degenerate
  simplex along the chosen surjection; and secS commutes with every
  degeneracy (by uniqueness in Eilenberg–Zilber).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC13

namespace Found

namespace IC

open Simp

universe w

/-- surjections do not raise dimension -/
theorem surj_le (Kc : CP.Classical') {m k : Nat} (η : DHom m k) (hs : Surj η) : k ≤ m :=
  strict_dim (φ := sec Kc η hs 0 (Nat.zero_le m)) (fun j hj =>
    pre_lt η (secf_spec Kc η hs (Nat.zero_le m) (Nat.le_of_lt hj)).1
      (by show η.f (secf Kc η hs 0 j) < η.f (secf Kc η hs 0 (j + 1))
          rw [(secf_spec Kc η hs (Nat.zero_le m) (Nat.le_of_lt hj)).2, (secf_spec Kc η hs (Nat.zero_le m) hj).2]
          exact Nat.lt_succ_self j))

variable (Kw : ClW.{w}) (Kc : CP.Classical') {K E : SSet.{w}} (π : PNat E K)
  (L0 : ∀ τ : (K.obj (0 : Nat)).car, ∃ e : (E.obj (0 : Nat)).car, (K.obj (0 : Nat)).eqv (π.app (0 : Nat) e) τ)

/-- equivalent simplices have the same section value -/
theorem secS_inv : ∀ (m : Nat) {τ τ' : (K.obj (m : Nat)).car}, (K.obj (m : Nat)).eqv τ τ' →
    secS Kw Kc π L0 m τ = secS Kw Kc π L0 m τ'
  | 0, τ, τ', e => (sec_zero Kw Kc π L0 τ).trans ((chT_ext Kw π L0 τ τ' _ _ (fun _ =>
      ⟨fun h => (K.obj _).trans h e, fun h => (K.obj _).trans h ((K.obj _).symm e)⟩)).trans
      (sec_zero Kw Kc π L0 τ').symm)
  | m' + 1, τ, τ', e => by
    have hz := ezC_ext Kw Kc e
    match Nat.lt_or_ge (ezC Kw Kc τ).1 (m' + 1) with
    | .inl hk =>
      rw [sec_deg Kw Kc π L0 τ hk, sec_deg Kw Kc π L0 τ' (hz ▸ hk), hz]
    | .inr hk =>
      have hk' : ¬ (ezC Kw Kc τ).1 < m' + 1 := Nat.not_lt_of_ge hk
      rw [sec_nd Kw Kc π L0 τ hk', sec_nd Kw Kc π L0 τ' (hz ▸ hk')]
      exact chT_ext Kw π L0 τ τ' _ _ (fun x =>
        ⟨fun ⟨h1, h2⟩ => ⟨(K.obj _).trans h1 e, fun j hj =>
            (secS_inv m' (K.map_eqv (face m' j) e)) ▸ h2 j hj⟩,
         fun ⟨h1, h2⟩ => ⟨(K.obj _).trans h1 ((K.obj _).symm e), fun j hj =>
            (secS_inv m' (K.map_eqv (face m' j) e)).symm ▸ h2 j hj⟩⟩)

include Kw in
/-- a simplex whose chosen decomposition has full dimension is non-degenerate -/
theorem nondeg_of_full {q : Nat} (x : (K.obj (q : Nat)).car) (h : ¬ (ezC Kw Kc x).1 < q) : NonDeg x :=
  fun ⟨k, θ, z, hs, hk, e⟩ =>
    match ezC_spec Kw Kc x, ez_exists Kc k k (Nat.le_refl k) z with
    | ⟨s1, s2, s3⟩, ⟨_, ζ, z0, t1, t2, t3⟩ =>
      have e2 : (K.obj (q : Nat)).eqv (mp K (ezC Kw Kc x).2.1 (ezC Kw Kc x).2.2) (mp K (dComp θ ζ) z0) :=
        (K.obj _).trans ((K.obj _).symm s3) ((K.obj _).trans e ((K.obj _).trans (mp_eqv K θ t3) (mp_comp K θ ζ z0)))
      have hd := ez_dim Kc s1 (surj_comp hs t1) s2 t2 e2
      h (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq hd) (surj_le Kc ζ t1)) hk)

/-- every section value is the pullback of the value at the chosen non-degenerate simplex -/
theorem secS_ez (q : Nat) (x : (K.obj (q : Nat)).car) :
    (E.obj (q : Nat)).eqv (secS Kw Kc π L0 q x)
      (mp E (ezC Kw Kc x).2.1 (secS Kw Kc π L0 (ezC Kw Kc x).1 (ezC Kw Kc x).2.2)) :=
  match Nat.lt_or_ge (ezC Kw Kc x).1 q with
  | .inl hk => match q, x, hk with
    | q' + 1, x, hk => by rw [sec_deg Kw Kc π L0 x hk]; exact (E.obj _).refl _
  | .inr hk => by
    have hnd := nondeg_of_full Kw Kc x (Nat.not_lt_of_ge hk)
    have sp := ezC_spec Kw Kc x
    have hle := surj_le Kc _ sp.1
    revert hk
    revert hle
    revert sp
    generalize ezC Kw Kc x = D
    intro sp hle hk
    obtain ⟨k, η, x0⟩ := D
    have hkq : k = q := Nat.le_antisymm hle hk
    cases hkq
    have u := ez_uniq Kc (η := η) (η' := dId _) sp.1 sp.2.1
      ((K.obj _).trans ((K.obj _).symm sp.2.2) ((K.obj _).symm (mp_idl K (dId _) (fun _ _ => rfl) x)))
    show (E.obj _).eqv _ (mp E η (secS Kw Kc π L0 _ x0))
    rw [secS_inv Kw Kc π L0 _ u.2]
    exact (E.obj _).symm (mp_idl E η u.1 _)

/-- section values commute with degeneracies -/
theorem secS_degen (q : Nat) (x : (K.obj (q : Nat)).car) (i : Nat) (hi : i ≤ q) :
    (E.obj (q + 1 : Nat)).eqv (secS Kw Kc π L0 (q + 1) (mp K (degen q i hi) x))
      (mp E (degen q i hi) (secS Kw Kc π L0 q x)) := by
  have sy := ezC_spec Kw Kc (mp K (degen q i hi) x)
  have sx := ezC_spec Kw Kc x
  have cx := secS_ez Kw Kc π L0 q x
  have ey : (K.obj (q + 1 : Nat)).eqv (mp K (degen q i hi) x)
      (mp K (dComp (degen q i hi) (ezC Kw Kc x).2.1) (ezC Kw Kc x).2.2) :=
    (K.obj _).trans (mp_eqv K _ sx.2.2) (mp_comp K _ _ _)
  have hd := ez_dim Kc sy.1 (surj_comp (surj_degen q i hi) sx.1) sy.2.1 sx.2.1
    ((K.obj _).trans ((K.obj _).symm sy.2.2) ey)
  have hk : (ezC Kw Kc (mp K (degen q i hi) x)).1 < q + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_eq hd) (surj_le Kc _ sx.1))
  rw [sec_deg Kw Kc π L0 _ hk]
  revert hd
  revert ey
  revert cx
  revert sx
  revert sy
  generalize ezC Kw Kc (mp K (degen q i hi) x) = Dy
  generalize ezC Kw Kc x = Dx
  intro sy sx cx ey hd
  obtain ⟨k, η, y0⟩ := Dy
  obtain ⟨k', η', x0⟩ := Dx
  cases hd
  have u := ez_uniq Kc sy.1 sy.2.1 ((K.obj _).trans ((K.obj _).symm sy.2.2) ey)
  show (E.obj _).eqv (mp E η (secS Kw Kc π L0 _ y0)) _
  rw [secS_inv Kw Kc π L0 _ u.2]
  exact (E.obj _).trans (mp_resp E u.1 _)
    ((E.obj _).trans ((E.obj _).symm (mp_comp E _ _ _)) (mp_eqv E _ ((E.obj _).symm cx)))

end IC

end Found

#print axioms Found.IC.surj_le
#print axioms Found.IC.secS_inv
#print axioms Found.IC.nondeg_of_full
#print axioms Found.IC.secS_ez
#print axioms Found.IC.secS_degen
