/-
  lib/acc/AccDegPartner.lean — T46 shared library, P vs NP cell 5' (round 735). **A nonzero high-degree coefficient
  needs a partner gate.** In an XOR of arbitrary count gates computing the second count bit (AccDegCancel), if gate g0
  contains a list L of k + 3 distinct inputs and its degree-(k+3) coefficient sub (k+3) (F g0) is true, then some other
  gate g /= g0 also contains L and has that coefficient true (partner). So a gate whose pair coefficient is 1 and whose
  set has at least 6 inputs (AccMobSym.gate_pair_high gives some d in 3..6 with coefficient 1) forces, for each of its
  d-subsets, a second gate through that subset.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDegCancel
namespace LibAccDegPartner
set_option autoImplicit false
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd)
open LibAccDegCancel (allB coefX deg_cancel)

/-- If the xor of c 0 .. c (r-1) is false and c g0 is true, some other c g is true. -/
def xorF (c : Nat → Bool) : Nat → Bool
  | 0 => false
  | r + 1 => xor (xorF c r) (c r)

theorem xorF_true (c : Nat → Bool) : ∀ r, xorF c r = true → ∃ g, g < r ∧ c g = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    cases e : c r
    · have h' : xor (xorF c r) false = true := by rw [← e]; exact h
      rw [Bool.xor_false] at h'
      obtain ⟨g, hg, cg⟩ := xorF_true c r h'
      exact ⟨g, Nat.lt_succ_of_lt hg, cg⟩
    · exact ⟨r, Nat.lt_succ_self r, e⟩

/-- Clearing c at g0 flips the xor when c g0 is true. -/
def clr (c : Nat → Bool) (g0 : Nat) : Nat → Bool := fun g => c g && !Nat.beq g g0

theorem xorF_clr (c : Nat → Bool) (g0 : Nat) (h0 : c g0 = true) : ∀ r, g0 < r → xorF (clr c g0) r = !(xorF c r)
  | 0, h => absurd h (Nat.not_lt_zero g0)
  | r + 1, h => by
    show xor (xorF (clr c g0) r) (c r && !Nat.beq r g0) = !(xor (xorF c r) (c r))
    cases Nat.lt_or_ge g0 r with
    | inl hl =>
      rw [xorF_clr c g0 h0 r hl, LibAccMod2Affine.beq_ne (Nat.ne_of_gt hl)]
      cases xorF c r <;> cases c r <;> rfl
    | inr hg =>
      have e : g0 = r := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have z : ∀ m, m ≤ g0 → xorF (clr c g0) m = xorF c m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          show xor (xorF (clr c g0) m) (c m && !Nat.beq m g0) = xor (xorF c m) (c m)
          rw [ih (Nat.le_of_succ_le hm), LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_le hm)), Bool.not_false,
            Bool.and_true]
      rw [← e, z g0 (Nat.le_refl g0), LibMod.beq_self, h0]
      cases xorF c g0 <;> rfl

theorem other (c : Nat → Bool) (r g0 : Nat) (hg0 : g0 < r) (h0 : c g0 = true) (hx : xorF c r = false) :
    ∃ g, g < r ∧ g ≠ g0 ∧ c g = true := by
  have t : xorF (clr c g0) r = true := by rw [xorF_clr c g0 h0 r hg0, hx]; rfl
  obtain ⟨g, hg, cg⟩ := xorF_true (clr c g0) r t
  have cg' : (c g && !Nat.beq g g0) = true := cg
  cases a : c g
  · rw [a] at cg'; exact Bool.noConfusion cg'
  · cases b : Nat.beq g g0
    · exact ⟨g, hg, fun e => by rw [e, LibMod.beq_self] at b; exact Bool.noConfusion b, a⟩
    · rw [a, b] at cg'; exact Bool.noConfusion cg'

theorem coefX_eq (L : List Nat) (S F : Nat → Nat → Bool) : ∀ r,
    coefX L S F r = xorF (fun g => allB L (S g) && sub L.length (F g)) r
  | 0 => rfl
  | r + 1 => by
    show xor (coefX L S F r) _ = xor (xorF _ r) _
    rw [coefX_eq L S F r]

/-- **A nonzero high-degree coefficient needs a partner gate.** -/
theorem partner (n r k : Nat) (S F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hl : L.length = k + 3)
    (g0 : Nat) (hg0 : g0 < r) (hin : allB L (S g0) = true) (hco : sub (k + 3) (F g0) = true) :
    ∃ g, g < r ∧ g ≠ g0 ∧ allB L (S g) = true ∧ sub (k + 3) (F g) = true := by
  have z := deg_cancel n r k S F hC L hnd hm hl
  rw [coefX_eq] at z
  have h0 : (allB L (S g0) && sub L.length (F g0)) = true := by rw [hin, hl, hco]; rfl
  obtain ⟨g, hg, hne, cg⟩ := other _ r g0 hg0 h0 z
  refine ⟨g, hg, hne, ?_, ?_⟩
  · cases a : allB L (S g)
    · rw [a] at cg; exact Bool.noConfusion cg
    · rfl
  · cases a : sub (k + 3) (F g)
    · rw [hl, a, Bool.and_false] at cg; exact Bool.noConfusion cg
    · rfl

end LibAccDegPartner

#print axioms LibAccDegPartner.xorF
#print axioms LibAccDegPartner.xorF_true
#print axioms LibAccDegPartner.clr
#print axioms LibAccDegPartner.xorF_clr
#print axioms LibAccDegPartner.other
#print axioms LibAccDegPartner.coefX_eq
#print axioms LibAccDegPartner.partner
