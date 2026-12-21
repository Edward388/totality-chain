/-
  lib/PtIrredSmall.lean — T46 shared library: polynomials of degree at most 3 without roots are
  irreducible, in the polynomial ring Pt K of lib/PolyCRing over a constructive field (no zero divisors,
  1 ≠ 0, decidable equality, inv with x ≠ 0 ⇒ x inv x = 1):
    linear_root          a polynomial of length 2 has a root
    irred_small          deg f ≤ 3, no root, f = g h  ⇒  g or h is a constant (length 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtVieta

namespace LibPtIrredSmall
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDeg LibPtRootBound

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **Linear polynomials have a root.** -/
theorem linear_root (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (g : Pt K)
    (hg : g.1.length = 1 + 1) : ∃ a : R, evP K a g = K.zero := by
  have htop := top_of_trim K g.1 1 g.2 hg
  cases hL : g.1 with
  | nil => rw [hL] at hg; exact absurd hg (fun h => nomatch h)
  | cons c0 t =>
    cases t with
    | nil => rw [hL] at hg; exact absurd (Nat.succ.inj hg) (fun h => nomatch h)
    | cons c1 u =>
      cases u with
      | cons c2 w => rw [hL] at hg; exact absurd (Nat.succ.inj (Nat.succ.inj hg)) (fun h => nomatch h)
      | nil =>
        rw [hL] at htop
        have h1 : K.mul c1 (inv c1) = K.one := hinv c1 htop
        refine ⟨K.mul (K.neg c0) (inv c1), ?_⟩
        show ev K g.1 _ = K.zero
        rw [hL]
        show K.add c0 (K.mul (K.mul (K.neg c0) (inv c1)) (K.add c1 (K.mul (K.mul (K.neg c0) (inv c1)) K.zero))) = K.zero
        have t : K.add c0 (K.mul (K.mul (K.neg c0) (inv c1)) (K.add c1 (K.mul (K.mul (K.neg c0) (inv c1)) K.zero)))
            = K.add c0 (K.mul (K.neg c0) (K.mul c1 (inv c1))) := by lib_ring
        rw [t, h1]; lib_ring

/-- **Degree ≤ 3 and no root ⇒ irreducible.** -/
theorem irred_small (hK : NoZD K) (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)
    (f g h : Pt K) (d : Nat) (hd : d ≤ 3) (hf : f.1.length = d + 1) (hnr : ∀ a, evP K a f ≠ K.zero)
    (e : f = (polyR K).mul g h) : g.1.length = 0 + 1 ∨ h.1.length = 0 + 1 := by
  have hf0 : f ≠ (polyR K).zero := fun h0 => by rw [h0] at hf; exact nomatch hf
  have hg0 : g ≠ (polyR K).zero := fun h0 => hf0 (by rw [e, h0]; lib_ring)
  have hh0 : h ≠ (polyR K).zero := fun h0 => hf0 (by rw [e, h0]; lib_ring)
  have noroot : ∀ k : Pt K, k.1.length = 1 + 1 → (f = (polyR K).mul g h) → (k = g ∨ k = h) → False := by
    intro k hk _ hkgh
    cases linear_root K inv hinv k hk with
    | intro a ha =>
      apply hnr a
      rw [e, evP_mul]
      cases hkgh with
      | inl hkg => rw [← hkg, ha]; lib_ring
      | inr hkh => rw [← hkh, ha]; lib_ring
  cases len_pos K g hg0 with
  | intro p hp =>
    cases len_pos K h hh0 with
    | intro q hq =>
      have hl := len_mul K hK g h p q hp hq
      rw [← e, hf] at hl
      have hpq : d = q + p := Nat.succ.inj hl
      cases p with
      | zero => exact Or.inl hp
      | succ p =>
        cases q with
        | zero => exact Or.inr hq
        | succ q =>
          cases p with
          | zero => exact absurd (noroot g hp e (Or.inl rfl)) (fun x => x)
          | succ p =>
            cases q with
            | zero => exact absurd (noroot h hq e (Or.inr rfl)) (fun x => x)
            | succ q =>
              have h4 : 2 + 2 ≤ q + 1 + 1 + (p + 1 + 1) :=
                Nat.add_le_add (Nat.le_add_left 2 q) (Nat.le_add_left 2 p)
              rw [← hpq] at h4
              exact absurd (Nat.le_trans h4 hd) (Nat.not_succ_le_self 3)

end LibPtIrredSmall

#print axioms LibPtIrredSmall.linear_root
#print axioms LibPtIrredSmall.irred_small
