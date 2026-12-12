/-
  lang/Euc7Gcd — T49 (ℓ = 7, Euclid step 12): **ℤ[ζ_7] is Euclidean for the norm**: gcds are linear combinations
  (Bezout) and Euclid's lemma holds. nrm = |NN| (Euc7Div), nrm_zero (Euc7Zero), edivr (Euc7Div.ediv7).
    nrm, Dvd', nrm_zero, edivr, egcd_base, egcd_exists, eeuclid
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc7Zero
import lang.GaussEuclid

namespace Euc7Gcd

open Euc7Gal Euc7Nm

def nrm (z : Z7) : Nat := Int.natAbs (Euc7Div.NN z)
def Dvd' (a b : Z7) : Prop := ∃ c, b = C7.mul a c

theorem nrm_zero (z : Z7) (h : nrm z = 0) : z = C7.zero :=
  Euc7Zero.nn_zero' z (GaussEuclid.natAbs_zero _ h)

theorem edivr (α β : Z7) (M : Nat) (hβ : nrm β = M + 1) : ∃ q, nrm (C7.add α (C7.neg (C7.mul q β))) < M + 1 :=
  match Euc7NNat.n7_nat β with
  | ⟨m, hm⟩ =>
    have hm' : m = M + 1 := by
      have h1 : Int.natAbs (Euc7Div.NN β) = M + 1 := hβ
      have h2 : Euc7Div.NN β = Int.ofNat m := hm
      rw [h2] at h1
      exact h1
    match Euc7Div.ediv7 α β M (by
        have h2 : Euc7Div.NN β = Int.ofNat m := hm
        rw [h2, hm']) with
    | ⟨q, r, hr, hlt⟩ => ⟨q, by
        show Int.natAbs (Euc7Div.NN (C7.add α (C7.neg (C7.mul q β)))) < M + 1
        rw [hr]
        exact hlt⟩

theorem egcd_base (α β : Z7) (hb : β = C7.zero) :
    ∃ d x y, d = C7.add (C7.mul x α) (C7.mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, C7.one, C7.zero, by rw [hb]; lib_ring, ⟨C7.one, by lib_ring⟩, ⟨C7.zero, by rw [hb]; lib_ring⟩⟩

/-- **gcd as a combination in ℤ[ζ_7].** -/
theorem egcd_exists : ∀ G (α β : Z7), nrm β ≤ G →
    ∃ d x y, d = C7.add (C7.mul x α) (C7.mul y β) ∧ Dvd' d α ∧ Dvd' d β
  | 0, α, β, hG => egcd_base α β (nrm_zero β (Nat.le_antisymm hG (Nat.zero_le _)))
  | G + 1, α, β, hG => by
    cases h : nrm β with
    | zero => exact egcd_base α β (nrm_zero β h)
    | succ M =>
        match edivr α β M h with
        | ⟨q, hq⟩ =>
          have hρ : nrm (C7.add α (C7.neg (C7.mul q β))) ≤ G :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_of_eq h.symm) hG))
          match egcd_exists G β _ hρ with
          | ⟨d, x, y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
            refine ⟨d, y, C7.add x (C7.neg (C7.mul y q)), by rw [hd]; lib_ring, ⟨C7.add (C7.mul q c1) c2, ?_⟩, ⟨c1, hc1⟩⟩
            have e : α = C7.add (C7.mul q β) (C7.add α (C7.neg (C7.mul q β))) := by lib_ring
            rw [e, hc2, hc1]
            lib_ring

/-- **Euclid's lemma in ℤ[ζ_7].** -/
theorem eeuclid (α β γ x y : Z7) (h1 : C7.add (C7.mul x α) (C7.mul y β) = C7.one) (h : Dvd' α (C7.mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨C7.add (C7.mul x γ) (C7.mul y c), by
      calc γ = C7.mul (C7.add (C7.mul x α) (C7.mul y β)) γ := by rw [h1]; lib_ring
        _ = C7.add (C7.mul (C7.mul x α) γ) (C7.mul y (C7.mul β γ)) := by lib_ring
        _ = C7.mul α (C7.add (C7.mul x γ) (C7.mul y c)) := by rw [hc]; lib_ring⟩

end Euc7Gcd

#print axioms Euc7Gcd.nrm
#print axioms Euc7Gcd.Dvd'
#print axioms Euc7Gcd.nrm_zero
#print axioms Euc7Gcd.edivr
#print axioms Euc7Gcd.egcd_base
#print axioms Euc7Gcd.egcd_exists
#print axioms Euc7Gcd.eeuclid
