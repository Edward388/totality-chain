/-
  lib/ScaleCert.lean — T46 shared library (G1931, G1933): Farkas-type linear certificates and scaled certificates
  (for certificates with rational coefficients, cleared by a common denominator D + 1).

    farkasTs, farkasF, farkasF_sound      P − Σ λ_i h_i has coefficients ≥ 0, h_i ≥ 0, variables ≥ 0 ⇒ P ≥ 0   (G1931)
    scaledF, scaledF_sound                handelF ((D + 1)·P) ⇒ P ≥ 0                                         (G1933)
    scaledSF, scaledSF_sound              the same with square terms (LibPsatzN.sosF)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsatzN

namespace LibScaleCert
open DetChain LibRing YMChain LibBernInterval LibPolyN LibPolyNFast LibPsatzN

def farkasTs : Nat → List Nat → List (Nat × List Nat)
  | _, [] => []
  | i, l :: ls => (l, unitE i) :: farkasTs (i + 1) ls

def farkasF (P : PEN) (hs : List PEN) (lams : List Nat) : Bool := handelF P hs (farkasTs 0 lams)

def scaledF (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) : Bool :=
  handelF (.mul (.c (Int.ofNat (D + 1))) P) gs ts

def scaledSF (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) : Bool :=
  sosF (.mul (.c (Int.ofNat (D + 1))) P) gs ts

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

/-- **G1931: Farkas-type certificate.** -/
theorem farkasF_sound (P : PEN) (hs : List PEN) (lams : List Nat) (h : farkasF P hs lams = true) (env : List R)
    (henv : EnvNN K O env) (hg : GensNNN K O env hs) : O.le K.zero (evalEN K env P) :=
  handelF_sound K O P hs _ h env henv hg

include h10 in
/-- **G1933: scaled Handelman certificate** ((D + 1)·P has a certificate ⇒ P ≥ 0). -/
theorem scaledF_sound (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) (h : scaledF D P gs ts = true)
    (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) := by
  have h1 : O.le K.zero (K.mul (castN K (D + 1)) (evalEN K env P)) := handelF_sound K O _ gs ts h env henv hg
  exact cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (castN_succ_ne K O h10 D) h1

include h10 in
theorem scaledSF_sound (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (h : scaledSF D P gs ts = true)
    (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) := by
  have h1 : O.le K.zero (K.mul (castN K (D + 1)) (evalEN K env P)) := sosF_sound K O _ gs ts h env henv hg
  exact cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (castN_succ_ne K O h10 D) h1

end

/-- 2 − x₀ − x₁ ≥ 0 from 1 − x₀ ≥ 0 and 1 − x₁ ≥ 0 (λ = 1, 1). -/
theorem farkas_ok : farkasF (.add (.c 2) (.neg (.add (.v 0) (.v 1)))) [.add (.c 1) (.neg (.v 0)), .add (.c 1) (.neg (.v 1))]
    [1, 1] = true := by decide +kernel

/-- x₀² − x₀ + 1, scaled by D + 1 = 4: 4(x₀² − x₀ + 1) = (2x₀ − 1)² + 3. -/
theorem scaled_ok : scaledSF 3 (.add (.add (.pow (.v 0) 2) (.neg (.v 0))) (.c 1)) []
    [(1, [], .add (.mul (.c 2) (.v 0)) (.c (-1)))] = true := by decide +kernel

/-- **Example: 0 ≤ x₀² − x₀ + 1** (scaled certificate with a square, one `decide +kernel`). -/
theorem scaled_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x) :
    O.le K.zero (evalEN K [x] (.add (.add (.pow (.v 0) 2) (.neg (.v 0))) (.c 1))) :=
  scaledSF_sound K O h10 3 _ [] _ scaled_ok [x] ⟨hx, trivial⟩ trivial

end LibScaleCert

#print axioms LibScaleCert.farkasF_sound
#print axioms LibScaleCert.scaledF_sound
#print axioms LibScaleCert.scaledSF_sound
#print axioms LibScaleCert.farkas_ok
#print axioms LibScaleCert.scaled_demo

#print axioms LibScaleCert.scaled_ok
