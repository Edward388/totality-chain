/-
  lang/H2NoOne — T51 / G4 (b1) at all n, (sw3) for the class (2, r, 2), r ∈ {θ, 1 − θ}: **the form takes no value 1**
  (so its minimum is 2 and it is not the class (1, 0, 1)): 2 H = N(2α + rβ) + N β (HermMin.aH, N r = 3); H = 1 forces
  N(2α + rβ) + N β = 2, and N = 2 is impossible (lang/NormSmall), while N β = 1 = N(2α + rβ) gives β = ±1 and an odd
  second coordinate 2α₂ ± 1 = 0.
    nat_two   a + b = 2 in ℕ: (2, 0), (1, 1), (0, 2)
    odd_p     2x + 1 ≠ 0,   odd_m   2x − 1 ≠ 0
    no_one    H_(2, r, 2)(α, β) ≠ 1
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.H1Vec
import lang.NormSmall
import lang.HermTwoB

namespace H2NoOne

open Euc11 (en nrm)
open HermRed (H ml)

theorem nat_two (a : Nat) : ∀ b : Nat, a + b = 2 → (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2)
  | 0, h => Or.inl ⟨h, rfl⟩
  | b + 1, h => by
    rcases H1Vec.nat_one a b (Nat.succ.inj h) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inl ⟨e1, by rw [e2]⟩)
    · exact Or.inr (Or.inr ⟨e1, by rw [e2]⟩)

theorem odd_p (x : Int) (h : ((2 : Nat) : Int) * x + 1 = 0) : False :=
  HermTwoB.two_ne_one (-x) (by
    show ((2 : Nat) : Int) * (-x) = 1
    generalize ((2 : Nat) : Int) = c at h ⊢
    exact (show c * (-x) = -(c * x + 1) + 1 by lib_int).trans (by rw [h]; rfl))

theorem odd_m (x : Int) (h : ((2 : Nat) : Int) * x + -1 = 0) : False :=
  HermTwoB.two_ne_one x (by
    show ((2 : Nat) : Int) * x = 1
    generalize ((2 : Nat) : Int) = c at h ⊢
    exact (show c * x = (c * x + -1) + 1 by lib_int).trans (by rw [h]; rfl))

theorem no_one (r : Int × Int) (hr : r = (0, 1) ∨ r = (1, -1)) (α β : Int × Int) : H 2 r 2 α β ≠ 1 := by
  intro h
  have a := HermMin.aH 2 2 r α β
  rw [h] at a
  have er : en r = 3 := by
    rcases hr with e | e
    · rw [e]; rfl
    · rw [e]; rfl
  rw [er] at a
  generalize hP : HermMin.add (HermMin.sc ((2 : Nat) : Int) α) (ml r β) = P at a
  have a' : (2 : Int) * 1 = en P + (2 * 2 - 3) * en β := a
  have s : en P + en β = 2 := by
    generalize en P = X at a'
    generalize en β = Y at a'
    exact (show X + Y = X + (2 * 2 - 3) * Y by lib_int).trans a'.symm
  rw [← Euc11.nrm_cast P, ← Euc11.nrm_cast β] at s
  have s' : nrm P + nrm β = 2 := Int.ofNat.inj s
  rcases nat_two (nrm P) (nrm β) s' with ⟨e1, _⟩ | ⟨e1, e2⟩ | ⟨_, e2⟩
  · exact NormSmall.no_two P e1
  · have p2 := congrArg Prod.snd hP
    rcases H1Vec.unit_of P e1 with eP | eP <;> rw [eP] at p2 <;>
      rcases H1Vec.unit_of β e2 with eb | eb <;> rw [eb] at p2 <;> rcases hr with e | e <;> rw [e] at p2
    · exact odd_p α.2 ((show ((2 : Nat) : Int) * α.2 + 1 = ((2 : Nat) : Int) * α.2 + ((0 : Int) * 0 + 1 * 1 + 1 * 0) by
        lib_int).trans p2)
    · exact odd_m α.2 ((show ((2 : Nat) : Int) * α.2 + -1 = ((2 : Nat) : Int) * α.2 + ((1 : Int) * 0 + (-1) * 1 + (-1) * 0) by
        lib_int).trans p2)
    · exact odd_m α.2 ((show ((2 : Nat) : Int) * α.2 + -1 = ((2 : Nat) : Int) * α.2 + ((0 : Int) * 0 + 1 * (-1) + 1 * 0) by
        lib_int).trans p2)
    · exact odd_p α.2 ((show ((2 : Nat) : Int) * α.2 + 1 = ((2 : Nat) : Int) * α.2 + ((1 : Int) * 0 + (-1) * (-1) + (-1) * 0) by
        lib_int).trans p2)
    · exact odd_p α.2 ((show ((2 : Nat) : Int) * α.2 + 1 = ((2 : Nat) : Int) * α.2 + ((0 : Int) * 0 + 1 * 1 + 1 * 0) by
        lib_int).trans p2)
    · exact odd_m α.2 ((show ((2 : Nat) : Int) * α.2 + -1 = ((2 : Nat) : Int) * α.2 + ((1 : Int) * 0 + (-1) * 1 + (-1) * 0) by
        lib_int).trans p2)
    · exact odd_m α.2 ((show ((2 : Nat) : Int) * α.2 + -1 = ((2 : Nat) : Int) * α.2 + ((0 : Int) * 0 + 1 * (-1) + 1 * 0) by
        lib_int).trans p2)
    · exact odd_p α.2 ((show ((2 : Nat) : Int) * α.2 + 1 = ((2 : Nat) : Int) * α.2 + ((1 : Int) * 0 + (-1) * (-1) + (-1) * 0) by
        lib_int).trans p2)
  · exact NormSmall.no_two β e2

end H2NoOne

#print axioms H2NoOne.nat_two
#print axioms H2NoOne.odd_p
#print axioms H2NoOne.odd_m
#print axioms H2NoOne.no_one
