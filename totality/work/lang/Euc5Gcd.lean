/-
  lang/Euc5Gcd — T49 (general α at ℓ = 5, step 15): **ℤ[ζ_5] is Euclidean for the norm**: gcds are linear
  combinations and Euclid's lemma holds (same descent as Euc11, with Euc5Div for the division step and Euc5Zero for
  norm 0).
    nrm, Dvd', nrm_zero, edivr, egcd_base, egcd_exists, eeuclid
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Div
import lang.Euc5Zero
import lang.GaussEuclid

namespace Euc5Gcd

open Euc5Form

def nrm (z : Int × Int × Int × Int) : Nat := Int.natAbs (N5 z.1 z.2.1 z.2.2.1 z.2.2.2)
def Dvd' (a b : Int × Int × Int × Int) : Prop := ∃ c, b = (Cyclo5.cyc5 LibInt.intR).mul a c

theorem nrm_zero : ∀ z : Int × Int × Int × Int, nrm z = 0 → z = (Cyclo5.cyc5 LibInt.intR).zero
  | (a, b, c, d), h =>
    match Euc5Zero.n5_zero a b c d (GaussEuclid.natAbs_zero _ h) with
    | ⟨ha, hb, hc, hd⟩ => by
      rw [ha, hb, hc, hd]
      all_goals exact rfl

/-- **Division with remainder in ℤ[ζ_5].** -/
theorem edivr : ∀ (α β : Int × Int × Int × Int) (M : Nat), nrm β = M + 1 →
    ∃ q, nrm ((Cyclo5.cyc5 LibInt.intR).add α ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q β))) < M + 1
  | (a0, a1, a2, a3), (b0, b1, b2, b3), M, hβ =>
    match Euc5Pos.n5_nat b0 b1 b2 b3 with
    | ⟨m, hm⟩ =>
      have hm' : m = M + 1 := by
        have h1 : Int.natAbs (N5 b0 b1 b2 b3) = M + 1 := hβ
        rw [hm] at h1
        exact h1
      match Euc5Div.ediv5 a0 a1 a2 a3 b0 b1 b2 b3 M (by rw [hm, hm']) with
      | ⟨q, r, hr, hlt⟩ => ⟨q, by
          show Int.natAbs (N5 ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).1
            ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).2.1
            ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).2.2.1
            ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).2.2.2) < M + 1
          rw [hr]
          exact hlt⟩

theorem egcd_base (α β : Int × Int × Int × Int) (hb : β = (Cyclo5.cyc5 LibInt.intR).zero) :
    ∃ d x y, d = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x α) ((Cyclo5.cyc5 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Cyclo5.cyc5 LibInt.intR).one, (Cyclo5.cyc5 LibInt.intR).zero, by rw [hb]; lib_ring, ⟨(Cyclo5.cyc5 LibInt.intR).one, by lib_ring⟩, ⟨(Cyclo5.cyc5 LibInt.intR).zero, by rw [hb]; lib_ring⟩⟩

/-- **gcd as a combination in ℤ[ζ_5].** -/
theorem egcd_exists : ∀ G (α β : Int × Int × Int × Int), nrm β ≤ G →
    ∃ d x y, d = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x α) ((Cyclo5.cyc5 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β
  | 0, α, β, hG => egcd_base α β (nrm_zero β (Nat.le_antisymm hG (Nat.zero_le _)))
  | G + 1, α, β, hG => by
    cases h : nrm β with
    | zero => exact egcd_base α β (nrm_zero β h)
    | succ M =>
        match edivr α β M h with
        | ⟨q, hq⟩ =>
          have hρ : nrm ((Cyclo5.cyc5 LibInt.intR).add α ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q β))) ≤ G :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq (Nat.le_trans (Nat.le_of_eq h.symm) hG))
          match egcd_exists G β _ hρ with
          | ⟨d, x, y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
            refine ⟨d, y, (Cyclo5.cyc5 LibInt.intR).add x ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul y q)), by rw [hd]; lib_ring, ⟨(Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul q c1) c2, ?_⟩, ⟨c1, hc1⟩⟩
            have e : α = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul q β) ((Cyclo5.cyc5 LibInt.intR).add α ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q β))) := by lib_ring
            rw [e, hc2, hc1]
            lib_ring

/-- **Euclid's lemma in ℤ[ζ_5].** -/
theorem eeuclid (α β γ x y : Int × Int × Int × Int) (h1 : (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x α) ((Cyclo5.cyc5 LibInt.intR).mul y β) = (Cyclo5.cyc5 LibInt.intR).one) (h : Dvd' α ((Cyclo5.cyc5 LibInt.intR).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x γ) ((Cyclo5.cyc5 LibInt.intR).mul y c), by
      calc γ = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x α) ((Cyclo5.cyc5 LibInt.intR).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul x α) γ) ((Cyclo5.cyc5 LibInt.intR).mul y ((Cyclo5.cyc5 LibInt.intR).mul β γ)) := by lib_ring
        _ = (Cyclo5.cyc5 LibInt.intR).mul α ((Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul x γ) ((Cyclo5.cyc5 LibInt.intR).mul y c)) := by rw [hc]; lib_ring⟩

end Euc5Gcd

#print axioms Euc5Gcd.nrm
#print axioms Euc5Gcd.Dvd'
#print axioms Euc5Gcd.nrm_zero
#print axioms Euc5Gcd.edivr
#print axioms Euc5Gcd.egcd_base
#print axioms Euc5Gcd.egcd_exists
#print axioms Euc5Gcd.eeuclid
