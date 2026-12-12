/-
  lang/RootCount — T51 / G4 (b1) at all n, tool for C(p) = p − χ(p) (sw1b (iii)): over 𝔽_p (p = 2m + 3),
  **#{u : u² = a} = 1 + χ(a)**.
    two_ne    t ≠ −t for t ≠ 0 (1 + 1 ≠ 0 since −1 ≠ 1);
    sq_eq     u² = t² ⇒ u = t ∨ u = −t;
    count     Σ_u δ(u², a) = 1 + χ(a) (a = 0: only u = 0; χ a = 1: a = t², u = ±t by JacobClass.square_of;
              χ a = −1: no root, since χ(u²) ∈ {0, 1}).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.ConicSum
import lang.JacobClass

namespace RootCount

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem two_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t : Zp (2 * m + 1 + 1))
    (ht : t ≠ (𝔽).zero) : t ≠ (𝔽).neg t := fun e => by
  have h2 : (𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) t = (𝔽).zero := by
    calc (𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) t = (𝔽).add t t := by lib_ring
      _ = (𝔽).add ((𝔽).neg t) t := by rw [← e]
      _ = (𝔽).zero := by lib_ring
  cases nozd (2 * m + 1) hpr _ _ h2 with
  | inl h11 =>
    apply ne_pm m
    calc (𝔽).neg (𝔽).one = (𝔽).add ((𝔽).neg (𝔽).one) (𝔽).zero := by lib_ring
      _ = (𝔽).add ((𝔽).neg (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one) := by rw [← h11]
      _ = (𝔽).one := by lib_ring
  | inr h0 => exact ht h0

theorem sq_eq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (u t : Zp (2 * m + 1 + 1))
    (h : (𝔽).mul u u = (𝔽).mul t t) : u = t ∨ u = (𝔽).neg t := by
  have h2 : (𝔽).mul ((𝔽).add u ((𝔽).neg t)) ((𝔽).add u t) = (𝔽).zero := by
    calc (𝔽).mul ((𝔽).add u ((𝔽).neg t)) ((𝔽).add u t) = (𝔽).add ((𝔽).mul u u) ((𝔽).neg ((𝔽).mul t t)) := by lib_ring
      _ = (𝔽).add ((𝔽).mul t t) ((𝔽).neg ((𝔽).mul t t)) := by rw [h]
      _ = (𝔽).zero := by lib_ring
  cases nozd (2 * m + 1) hpr _ _ h2 with
  | inl h1 =>
    refine Or.inl ?_
    calc u = (𝔽).add ((𝔽).add u ((𝔽).neg t)) t := by lib_ring
      _ = (𝔽).add (𝔽).zero t := by rw [h1]
      _ = t := by lib_ring
  | inr h1 =>
    refine Or.inr ?_
    calc u = (𝔽).add ((𝔽).add u t) ((𝔽).neg t) := by lib_ring
      _ = (𝔽).add (𝔽).zero ((𝔽).neg t) := by rw [h1]
      _ = (𝔽).neg t := by lib_ring

theorem int_one_ne : (1 : Int) ≠ -1 := fun h => by
  have e : Int.negSucc 0 = Int.ofNat 1 := h.symm
  exact Int.noConfusion e

theorem zeros : ∀ l : List (Zp (2 * m + 1 + 1)), sumK LibInt.intR (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by
    show LibInt.intR.add 0 (sumK LibInt.intR (fun _ => (0 : Int)) l) = 0
    rw [zeros l]
    rfl

/-- **#{u : u² = a} = 1 + χ(a).** -/
theorem count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun u => delta LibInt.intR ((𝔽).mul u u) a) (L m) = 1 + chi m a := by
  by_cases h0 : a = (𝔽).zero
  · have pt : ∀ u : Zp (2 * m + 1 + 1), delta LibInt.intR ((𝔽).mul u u) a = delta LibInt.intR u (𝔽).zero := fun u => by
      rw [h0]
      by_cases hu : u = (𝔽).zero
      · rw [hu, DetChain.zero_mul']
      · have hne : (𝔽).mul u u ≠ (𝔽).zero := fun e => by
          cases nozd (2 * m + 1) hpr _ _ e with
          | inl h => exact hu h
          | inr h => exact hu h
        show (if (𝔽).mul u u = (𝔽).zero then (1 : Int) else 0) = (if u = (𝔽).zero then (1 : Int) else 0)
        rw [ite_neg' _ _ hne, ite_neg' _ _ hu]
    rw [sumK_ext LibInt.intR _ _ pt, h0, chi_zero]
    exact CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (𝔽).zero
  · by_cases hp : Frobenius.pw (𝔽) a (m + 1) = (𝔽).one
    · have hc : chi m a = 1 := chi_one_of m a h0 hp
      match JacobClass.square_of m hpr a hc with
      | ⟨t, ht, htt⟩ =>
        have hd := two_ne m hpr t ht
        have pt : ∀ u : Zp (2 * m + 1 + 1), delta LibInt.intR ((𝔽).mul u u) a
            = LibInt.intR.add (delta LibInt.intR u t) (delta LibInt.intR u ((𝔽).neg t)) := fun u => by
          rw [← htt]
          show (if (𝔽).mul u u = (𝔽).mul t t then (1 : Int) else 0)
            = (if u = t then (1 : Int) else 0) + (if u = (𝔽).neg t then (1 : Int) else 0)
          by_cases h1 : u = t
          · rw [h1, ite_pos' _ _ rfl, ite_pos' _ _ rfl, ite_neg' _ _ hd]
            all_goals rfl
          · by_cases h2 : u = (𝔽).neg t
            · rw [h2, ite_pos' _ _ (show (𝔽).mul ((𝔽).neg t) ((𝔽).neg t) = (𝔽).mul t t by lib_ring),
                ite_neg' _ _ (fun e => hd e.symm), ite_pos' _ _ rfl]
              all_goals rfl
            · have h3 : (𝔽).mul u u ≠ (𝔽).mul t t := fun e => by
                cases sq_eq m hpr u t e with
                | inl h => exact h1 h
                | inr h => exact h2 h
              rw [ite_neg' _ _ h3, ite_neg' _ _ h1, ite_neg' _ _ h2]
              all_goals rfl
        rw [sumK_ext LibInt.intR _ _ pt, sumK_add, hc]
        have c1 : sumK LibInt.intR (fun u => delta LibInt.intR u t) (L m) = 1 :=
          CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR t
        have c2 : sumK LibInt.intR (fun u => delta LibInt.intR u ((𝔽).neg t)) (L m) = 1 :=
          CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR ((𝔽).neg t)
        rw [c1, c2]
        all_goals rfl
    · have hc : chi m a = -1 := chi_neg_of m a h0 hp
      have pt : ∀ u : Zp (2 * m + 1 + 1), delta LibInt.intR ((𝔽).mul u u) a = 0 := fun u => by
        have hne : (𝔽).mul u u ≠ a := fun e => by
          by_cases hu : u = (𝔽).zero
          · apply h0
            rw [← e, hu, DetChain.zero_mul']
          · have h1 := chi_sq m hpr u hu
            rw [e, hc] at h1
            exact int_one_ne h1.symm
        show (if (𝔽).mul u u = a then (1 : Int) else 0) = 0
        rw [ite_neg' _ _ hne]
      rw [sumK_ext LibInt.intR _ _ pt, zeros m (L m), hc]
      all_goals rfl

end RootCount

#print axioms RootCount.two_ne
#print axioms RootCount.sq_eq
#print axioms RootCount.int_one_ne
#print axioms RootCount.zeros
#print axioms RootCount.count
