/-
  lib/PtGcdMonic.lean — T46 shared library: monic normalization in the polynomial ring Pt K of
  lib/PolyCRing:
    monic_normalize      inv on nonzero elements: g ≠ 0  ⇒  g = c · g' with g' monic and c v = 1 for some v
    monic_ne_zero        1 ≠ 0: a monic polynomial is nonzero
    monic_assoc_eq       NoZD, 1 ≠ 0: monic d1, d2 dividing each other are equal
  Hence a monic gcd (lib/PtBezout, normalized) is unique.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtSqfree

namespace LibPtGcdMonic
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDomain LibPtDeg
  LibPtRootBound LibPtUnits LibPtDivMonic LibPtDivUnit LibPtMonicProd LibPtBezout LibPtChebDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem monic_normalize (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (g : Pt K)
    (hg : g ≠ (polyR K).zero) : ∃ (n : Nat) (c v : R) (g' : Pt K),
      Monic K n g' ∧ g = (polyR K).mul (Cp K c) g' ∧ K.mul c v = K.one := by
  cases len_pos K g hg with
  | intro n hn =>
    have htop := top_of_trim K g.1 n g.2 hn
    have hm := unit_scale_monic K g n _ (inv (cf K g.1 n)) (hinv _ htop) rfl
      (fun j hj => cf_ge K g.1 j (by rw [hn]; exact hj))
    refine ⟨n, cf K g.1 n, inv (cf K g.1 n), _, hm, ?_, hinv _ htop⟩
    have t : (polyR K).mul (Cp K (cf K g.1 n)) ((polyR K).mul (Cp K (inv (cf K g.1 n))) g)
        = (polyR K).mul ((polyR K).mul (Cp K (cf K g.1 n)) (Cp K (inv (cf K g.1 n)))) g := by lib_ring
    rw [t, Cp_mul, hinv _ htop]; show g = (polyR K).mul (polyR K).one g; lib_ring

theorem monic_ne_zero (h10 : K.one ≠ K.zero) (n : Nat) (g : Pt K) (hg : Monic K n g) : g ≠ (polyR K).zero :=
  fun h0 => h10 (hg.1.symm.trans (by rw [h0]; exact cf_ge K [] n (Nat.zero_le n)))

/-- A multiple c·d of a monic d by a constant has coefficients scaled by c. -/
theorem cf_const_mul (k : R) (d : Pt K) (j : Nat) : cf K ((polyR K).mul d (Cp K k)).1 j = K.mul k (cf K d.1 j) := by
  rw [show (polyR K).mul d (Cp K k) = (polyR K).mul (Cp K k) d by lib_ring, cf_CmulT]

/-- **Monic polynomials dividing each other are equal.** -/
theorem monic_assoc_eq (hK : NoZD K) (h10 : K.one ≠ K.zero) (n1 n2 : Nat) (d1 d2 : Pt K)
    (h1 : Monic K n1 d1) (h2 : Monic K n2 d2) (a12 : PDvd K d1 d2) (a21 : PDvd K d2 d1) : d1 = d2 := by
  cases a12 with
  | intro c hc =>
    cases a21 with
    | intro c' hc' =>
      have hcc : (polyR K).mul c c' = (polyR K).one := by
        have e0 : (polyR K).mul d1 ((polyR K).add ((polyR K).mul c c') ((polyR K).neg (polyR K).one)) = (polyR K).zero := by
          have t : (polyR K).mul d1 ((polyR K).add ((polyR K).mul c c') ((polyR K).neg (polyR K).one))
              = (polyR K).add ((polyR K).mul ((polyR K).mul d1 c) c') ((polyR K).neg d1) := by lib_ring
          rw [t, ← hc, ← hc']; lib_ring
        cases pt_nozd K hK _ _ e0 with
        | inl h0 => exact absurd h0 (monic_ne_zero K h10 n1 d1 h1)
        | inr h0 =>
          have t : (polyR K).mul c c' = (polyR K).add ((polyR K).add ((polyR K).mul c c') ((polyR K).neg (polyR K).one))
            (polyR K).one := by lib_ring
          rw [t, h0]; lib_ring
      cases unit_const K hK h10 c c' hcc with
      | intro k hk =>
        cases hk with
        | intro k' hk' =>
          cases unit_const K hK h10 c' c (by rw [← hcc]; lib_ring) with
          | intro m hm =>
            cases hm with
            | intro m' hm' =>
              rw [hk'.1] at hc
              rw [hm'.1] at hc'
              -- degrees agree
              have le21 : n2 ≤ n1 := by
                cases Nat.lt_or_ge n1 n2 with
                | inr h => exact h
                | inl h =>
                  have e := h2.1
                  rw [hc, cf_const_mul, h1.2 n2 h] at e
                  exact absurd (e.symm.trans (by lib_ring)) h10
              have le12 : n1 ≤ n2 := by
                cases Nat.lt_or_ge n2 n1 with
                | inr h => exact h
                | inl h =>
                  have e := h1.1
                  rw [hc', cf_const_mul, h2.2 n1 h] at e
                  exact absurd (e.symm.trans (by lib_ring)) h10
              have hn : n1 = n2 := Nat.le_antisymm le12 le21
              have hk1 : k = K.one := by
                have e := h2.1
                rw [hc, cf_const_mul, ← hn, h1.1] at e
                exact (by lib_ring : k = K.mul k K.one).trans e
              rw [hc, hk1]; show d1 = (polyR K).mul d1 (polyR K).one; lib_ring

end LibPtGcdMonic

#print axioms LibPtGcdMonic.monic_normalize
#print axioms LibPtGcdMonic.monic_ne_zero
#print axioms LibPtGcdMonic.cf_const_mul
#print axioms LibPtGcdMonic.monic_assoc_eq
