/-
  lib/ResClassify.lean — T46 shared library, cycle 262: residue classification framework.

    classify     d₁, d₂ ∣ m, 0 < m: if for all r < m, T₁(r mod d₁) ∧ T₂(r mod d₂) ⇒ S r (finite check, decide)
                 T₁(x mod d₁), T₂(x mod d₂) ⇒ S(x mod m)
    combine24    x ≡ 1, 3 (mod 8), x ≡ 1 (mod 3) ⇒ x ≡ 1 or 19 (mod 24)        (agent1 Inf19mod24.combine)
    combine_8_12 x ≡ 1, 3 (mod 8), x ≡ 1, 11 (mod 12) ⇒ x ≡ 1 or 11 (mod 24)  (agent1 Inf11mod24.combine11; cycle 291)
  Lean 4 core only, no axioms.
-/
import lib.SqRes24

namespace LibResClassify
open LibMod LibSqRes24

theorem classify {d₁ d₂ m : Nat} (h1 : 0 < d₁) (h2 : 0 < d₂) (hm : 0 < m) (hd1 : d₁ ∣ m) (hd2 : d₂ ∣ m)
    (T₁ T₂ S : Nat → Bool) (hall : ∀ r, r < m → T₁ (md d₁ r) = true → T₂ (md d₂ r) = true → S r = true)
    (x : Nat) (hx1 : T₁ (md d₁ x) = true) (hx2 : T₂ (md d₂ x) = true) : S (md m x) = true :=
  hall (md m x) (md_lt hm x) (by rw [md_div h1 hd1]; exact hx1) (by rw [md_div h2 hd2]; exact hx2)

set_option maxRecDepth 20000 in
theorem combine24 (x : Nat) (h8 : md 8 x = 1 ∨ md 8 x = 3) (h3 : md 3 x = 1) : md 24 x = 1 ∨ md 24 x = 19 := by
  have := classify (d₁ := 8) (d₂ := 3) (m := 24) (by decide) (by decide) (by decide) ⟨3, rfl⟩ ⟨8, rfl⟩
    (fun a => Nat.beq a 1 || Nat.beq a 3) (fun b => Nat.beq b 1) (fun r => Nat.beq r 1 || Nat.beq r 19)
    (by decide) x
    (by cases h8 with
        | inl e => rw [e]; rfl
        | inr e => rw [e]; rfl)
    (by rw [h3]; rfl)
  generalize md 24 x = r at this
  have key : ∀ r, (Nat.beq r 1 || Nat.beq r 19) = true → r = 1 ∨ r = 19 := by
    intro r hr
    cases e1 : Nat.beq r 1
    · rw [e1] at hr; exact Or.inr (beq_true hr)
    · exact Or.inl (beq_true e1)
  exact key r this

theorem or_beq {r a b : Nat} (h : (Nat.beq r a || Nat.beq r b) = true) : r = a ∨ r = b := by
  cases e1 : Nat.beq r a
  · rw [e1] at h; exact Or.inr (beq_true h)
  · exact Or.inl (beq_true e1)

set_option maxRecDepth 20000 in
theorem combine_8_12 (x : Nat) (h8 : md 8 x = 1 ∨ md 8 x = 3) (h12 : md 12 x = 1 ∨ md 12 x = 11) :
    md 24 x = 1 ∨ md 24 x = 11 := by
  have := classify (d₁ := 8) (d₂ := 12) (m := 24) (by decide) (by decide) (by decide) ⟨3, rfl⟩ ⟨2, rfl⟩
    (fun a => Nat.beq a 1 || Nat.beq a 3) (fun b => Nat.beq b 1 || Nat.beq b 11) (fun r => Nat.beq r 1 || Nat.beq r 11)
    (by decide) x
    (by cases h8 with
        | inl e => rw [e]; rfl
        | inr e => rw [e]; rfl)
    (by cases h12 with
        | inl e => rw [e]; rfl
        | inr e => rw [e]; rfl)
  exact or_beq this

end LibResClassify

#print axioms LibResClassify.classify
#print axioms LibResClassify.combine24
#print axioms LibResClassify.combine_8_12

#print axioms LibResClassify.or_beq
