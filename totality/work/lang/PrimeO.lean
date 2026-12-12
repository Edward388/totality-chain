/-
  lang/PrimeO — T51 / G4 (b1) at all n, tool for R(p^i) (sw1b (iv)): **Euclid's lemma for an irreducible π of O = ℤ[θ]**,
  θ = (1 + √−11)/2: if every factorisation π = d c has a unit factor (nrm d = 1 or nrm c = 1), then π | a b ⇒ π | a ∨ π | b.
  From Euc11.egcd_exists (d = x π + y a, d | π, d | a): d a unit gives a Bézout relation for π, a (Euc11.eeuclid);
  c a unit makes π an associate of d, so π | a. irr_of_norm: an element of prime norm is irreducible (en_mul);
  irr_inert: if no element has prime norm P, then P itself is irreducible (FTAChain.euclid_core on N d · N c = P²).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc11

namespace PrimeO

open Euc11 (en nrm cj Dvd' nrm_cast mul_cj egcd_exists eeuclid en_rep en_mul)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem unit_inv (u : Int × Int) (h : nrm u = 1) : (𝕆).mul u (cj u) = (𝕆).one := by
  have hen : en u = 1 := (nrm_cast u).symm.trans (by rw [h]; all_goals rfl)
  rw [mul_cj, hen]
  all_goals rfl

/-- **Euclid's lemma for an irreducible element.** -/
theorem euclid (π a b : Int × Int) (hirr : ∀ d c, π = (𝕆).mul d c → nrm d = 1 ∨ nrm c = 1)
    (h : Dvd' π ((𝕆).mul a b)) : Dvd' π a ∨ Dvd' π b :=
  match egcd_exists (nrm a) π a (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨c, hc⟩, ⟨e, he⟩⟩ => by
    cases hirr d c hc with
    | inl h1 =>
      have hu := unit_inv d h1
      refine Or.inr (eeuclid π a b ((𝕆).mul x (cj d)) ((𝕆).mul y (cj d)) ?_ h)
      calc (𝕆).add ((𝕆).mul ((𝕆).mul x (cj d)) π) ((𝕆).mul ((𝕆).mul y (cj d)) a)
          = (𝕆).mul ((𝕆).add ((𝕆).mul x π) ((𝕆).mul y a)) (cj d) := by lib_ring
        _ = (𝕆).mul d (cj d) := by rw [← hd]
        _ = (𝕆).one := hu
    | inr h1 =>
      have hu := unit_inv c h1
      refine Or.inl ⟨(𝕆).mul (cj c) e, ?_⟩
      calc a = (𝕆).mul d e := he
        _ = (𝕆).mul ((𝕆).mul d ((𝕆).mul c (cj c))) e := by rw [hu]; lib_ring
        _ = (𝕆).mul ((𝕆).mul ((𝕆).mul d c) (cj c)) e := by lib_ring
        _ = (𝕆).mul π ((𝕆).mul (cj c) e) := by rw [← hc]; lib_ring

/-- **An element of prime norm is irreducible** (P prime in the form a b = P ⇒ a = 1 ∨ b = 1). -/
theorem irr_of_norm (π : Int × Int) (P : Nat) (hn : nrm π = P) (hp : ∀ a b : Nat, a * b = P → a = 1 ∨ b = 1) :
    ∀ d c, π = (𝕆).mul d c → nrm d = 1 ∨ nrm c = 1 := fun d c h =>
  match en_rep d, en_rep c with
  | ⟨a, ha⟩, ⟨b, hb⟩ => by
    have e1 : en π = en d * en c := by rw [h]; exact en_mul d c
    have e2 : Int.ofNat P = Int.ofNat (a * b) := by
      rw [← hn, nrm_cast, e1, ha, hb]
      all_goals rfl
    cases hp a b (Int.ofNat.inj e2).symm with
    | inl h1 =>
      refine Or.inl ?_
      show Int.natAbs (en d) = 1
      rw [ha]
      exact h1
    | inr h1 =>
      refine Or.inr ?_
      show Int.natAbs (en c) = 1
      rw [hb]
      exact h1

theorem sq_ne (j : Nat) : (j + 1 + 1) * (j + 1 + 1) ≠ 0 := fun h => Nat.noConfusion h

theorem nrm_of (d : Int × Int) (a : Nat) (ha : en d = Int.ofNat a) : nrm d = a := by
  show Int.natAbs (en d) = a
  rw [ha]
  all_goals rfl

/-- **An inert prime is irreducible**: if no element has norm P = j + 2 (P prime), then P = d c forces a unit factor. -/
theorem irr_inert (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hno : ∀ z, nrm z ≠ j + 1 + 1) :
    ∀ d c, (Int.ofNat (j + 1 + 1), (0 : Int)) = (𝕆).mul d c → nrm d = 1 ∨ nrm c = 1 := fun d c h =>
  match en_rep d, en_rep c with
  | ⟨a, ha⟩, ⟨b, hb⟩ => by
    have e1 : en (Int.ofNat (j + 1 + 1), (0 : Int)) = en d * en c := by rw [h]; exact en_mul d c
    have e3 : en (Int.ofNat (j + 1 + 1), (0 : Int)) = Int.ofNat ((j + 1 + 1) * (j + 1 + 1)) := by
      show Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) + Int.ofNat (j + 1 + 1) * 0 + 3 * (0 * 0) = Int.ofNat ((j + 1 + 1) * (j + 1 + 1))
      calc Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) + Int.ofNat (j + 1 + 1) * 0 + 3 * (0 * 0)
          = Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) := by lib_int
        _ = Int.ofNat ((j + 1 + 1) * (j + 1 + 1)) := rfl
    have e2 : Int.ofNat ((j + 1 + 1) * (j + 1 + 1)) = Int.ofNat (a * b) := by
      rw [← e3, e1, ha, hb]
      all_goals rfl
    have hab : a * b = (j + 1 + 1) * (j + 1 + 1) := (Int.ofNat.inj e2).symm
    have hd := nrm_of d a ha
    have hc := nrm_of c b hb
    by_cases ha1 : a = 1
    · exact Or.inl (hd.trans ha1)
    by_cases hb1 : b = 1
    · exact Or.inr (hc.trans hb1)
    exfalso
    cases a with
    | zero => exact sq_ne j (hab.symm.trans (Nat.zero_mul b))
    | succ a' =>
      cases FTAChain.euclid_core j a' b hpr ⟨j + 1 + 1, hab⟩ with
      | inl hdv =>
        match hdv with
        | ⟨u, hu⟩ =>
          have t : (j + 1 + 1) * (u * b) = (j + 1 + 1) * (j + 1 + 1) := by
            rw [← hab, hu]; lib_nat
          have hub : u * b = j + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) t
          cases hpr b ⟨u, hub.symm⟩ with
          | inl h1 => exact hb1 h1
          | inr hbP =>
            have t2 : (j + 1 + 1) * u = (j + 1 + 1) * 1 := by
              calc (j + 1 + 1) * u = u * b := by rw [hbP]; lib_nat
                _ = j + 1 + 1 := hub
                _ = (j + 1 + 1) * 1 := by lib_nat
            have hu1 : u = 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) t2
            apply hno d
            rw [hd, hu, hu1]
            lib_nat
      | inr hdv =>
        match hdv with
        | ⟨v, hv⟩ =>
          have t : (j + 1 + 1) * ((a' + 1) * v) = (j + 1 + 1) * (j + 1 + 1) := by
            rw [← hab, hv]; lib_nat
          have hav : (a' + 1) * v = j + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) t
          cases hpr (a' + 1) ⟨v, by rw [← hav]; lib_nat⟩ with
          | inl h1 => exact ha1 h1
          | inr haP => exact hno d (hd.trans haP)

end PrimeO

#print axioms PrimeO.unit_inv
#print axioms PrimeO.euclid
#print axioms PrimeO.irr_of_norm
#print axioms PrimeO.sq_ne
#print axioms PrimeO.nrm_of
#print axioms PrimeO.irr_inert
