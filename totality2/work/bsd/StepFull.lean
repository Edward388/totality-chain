/-
  bsd/StepFull.lean — T39 (goal G289e-7b3): TransStep2.step with the torsion case made exact.  For P₁, P₂ away from
  E[2] with x₁ ≠ x₂ and classes (β₁, β₂), (γ₁, γ₂), the third chord point P₃ either is a point of E[2] whose class
  is exactly (β₁ ⊕ γ₁, β₂ ⊕ γ₂) — (0,0): ((−1), (−n)), (n,0): ((n), (2)), (−n,0): ((−n), (−2n)) — or is away from
  E[2] with that class.
    TorCls       x is a 2-torsion abscissa and (δ₁, δ₂) its class
    step_full    the exact dichotomy
  Lean 4 core plus bsd/TransStep2.
-/
import bsd.TransStep2

namespace StepFull
open DetChain LibRing LibRat LibInt QModel QCls B5S TransStep TransQ TransStep2

/-- the class of a point of E[2] (bits sign, 2, 3, 73, 97 of x and of x − n) -/
def TorCls (x : Q) (δ1 δ2 : B5) : Prop :=
  (x = zeroQ ∧ δ1 = ⟨true, false, false, false, false⟩ ∧ δ2 = ⟨true, true, true, true, true⟩) ∨
  (x = nQ ∧ δ1 = ⟨false, true, true, true, true⟩ ∧ δ2 = ⟨false, true, false, false, false⟩) ∨
  (x = negQ nQ ∧ δ1 = ⟨true, true, true, true, true⟩ ∧ δ2 = ⟨true, false, true, true, true⟩)

/-- **The chord step with the torsion classes made explicit.** -/
theorem step_full (x1 y1 x2 y2 : Q) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (h12 : x1 ≠ x2)
    (β1 β2 γ1 γ2 : B5) (hc1 : HC x1 β1 β2) (hc2 : HC x2 γ1 γ2) (nd1 : ND x1) (nd2 : ND x2) :
    TorCls (x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2) ∨
      (ND (x3 x1 y1 x2 y2) ∧ HC (x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2)) := by
  obtain ⟨nx1, nxn1, nxm1⟩ := nd1
  obtain ⟨nx2, nxn2, nxm2⟩ := nd2
  obtain ⟨T1, eT1⟩ := cls3 x1 y1 o1 β1 β2 hc1 nx1 nxn1
  obtain ⟨T2, eT2⟩ := cls3 x2 y2 o2 γ1 γ2 hc2 nx2 nxn2
  obtain ⟨s1, r1, _, _, ex1, exn1⟩ := hc1
  obtain ⟨s2, r2, _, _, ex2, exn2⟩ := hc2
  have ex1' : sub ratR x1 zeroQ = ratR.mul (cq β1) (ratR.mul s1 s1) := (sub0 x1).trans ex1
  have ex2' : sub ratR x2 zeroQ = ratR.mul (cq γ1) (ratR.mul s2 s2) := (sub0 x2).trans ex2
  have hab0 : ratR.mul (sub ratR x1 zeroQ) (sub ratR x2 zeroQ) ≠ zeroQ := by
    rw [sub0 x1, sub0 x2]; exact mul_ne _ _ nx1 nx2
  have habn := mul_ne _ _ nxn1 nxn2
  have habm := mul_ne _ _ nxm1 nxm2
  have ch0 := chord_Q x1 y1 x2 y2 h12 o1 o2 zeroQ (Or.inl rfl)
  have chn := chord_Q x1 y1 x2 y2 h12 o1 o2 nQ (Or.inr (Or.inl rfl))
  have chm := chord_Q x1 y1 x2 y2 h12 o1 o2 (negQ nQ) (Or.inr (Or.inr rfl))
  -- the three coordinates of P₃ as classes (whenever defined)
  have c0 := third_cq β1 γ1 _ _ _ s1 s2 _ ex1' ex2' hab0 ch0
  have cn := third_cq β2 γ2 _ _ _ r1 r2 _ exn1 exn2 habn chn
  have cm := third_cq (β1.xor β2) (γ1.xor γ2) _ _ _ T1 T2 _ eT1 eT2 habm chm
  have hx4 := xor4B β1 β2 γ1 γ2
  cases Int.decEq (x3 x1 y1 x2 y2).num 0 with
  | isTrue h0 =>
    have hz : x3 x1 y1 x2 y2 = zeroQ := zero_eq _ h0
    obtain ⟨Tn, eTn⟩ := cn
    obtain ⟨Tm, eTm⟩ := cm
    rw [hz, tor_0n] at eTn
    rw [hz, tor_0m] at eTm
    have d2 := bits_of_eq KT0 _ 1 one_ne Tn eTn
    have d12 := bits_of_eq KN _ 1 one_ne Tm eTm
    rw [hx4] at d12
    exact Or.inl (Or.inl ⟨hz, solve _ _ _ _ d12 d2, d2⟩)
  | isFalse h0 =>
    have hz : x3 x1 y1 x2 y2 ≠ zeroQ := ne_of_num h0
    cases Int.decEq (sub ratR (x3 x1 y1 x2 y2) nQ).num 0 with
    | isTrue h1 =>
      have hn : x3 x1 y1 x2 y2 = nQ := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h1)
      obtain ⟨T0', eT0⟩ := c0
      obtain ⟨Tm, eTm⟩ := cm
      rw [hn, tor_n0] at eT0
      rw [hn, tor_nm] at eTm
      have d1 := bits_of_eq KN _ 1 one_ne T0' eT0
      have d12 := bits_of_eq K2N _ 2 two_ne Tm eTm
      rw [hx4] at d12
      exact Or.inl (Or.inr (Or.inl ⟨hn, d1, solve2 _ _ _ _ d12 d1⟩))
    | isFalse h1 =>
      have hn : sub ratR (x3 x1 y1 x2 y2) nQ ≠ zeroQ := ne_of_num h1
      cases Int.decEq (sub ratR (x3 x1 y1 x2 y2) (negQ nQ)).num 0 with
      | isTrue h2 =>
        have hm : x3 x1 y1 x2 y2 = negQ nQ := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h2)
        obtain ⟨T0', eT0⟩ := c0
        obtain ⟨Tn, eTn⟩ := cn
        rw [hm, tor_m0] at eT0
        rw [hm, tor_mn] at eTn
        have d1 := bits_of_eq KT0 _ 1 one_ne T0' eT0
        have d2 := bits_of_eq Km2N _ 2 two_ne Tn eTn
        exact Or.inl (Or.inr (Or.inr ⟨hm, d1, d2⟩))
      | isFalse h2 =>
        right
        have hm : sub ratR (x3 x1 y1 x2 y2) (negQ nQ) ≠ zeroQ := ne_of_num h2
        obtain ⟨A, eA⟩ := c0
        obtain ⟨B, eB⟩ := cn
        have h0' : sub ratR (x3 x1 y1 x2 y2) zeroQ ≠ zeroQ := by rw [sub0]; exact hz
        refine ⟨⟨hz, hn, hm⟩, ?_⟩
        unfold HC HasCls
        exact ⟨A, B, T_ne _ _ A h0' eA, T_ne _ _ B hn eB, (sub0 _).symm.trans eA, eB⟩

end StepFull

#print axioms StepFull.step_full
