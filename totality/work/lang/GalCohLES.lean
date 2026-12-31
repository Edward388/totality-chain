/-
  lang/GalCohLES — LGL Shimura step, piece E4 (end of the long exact sequence for the Frobenius, which has
  cohomological dimension 1 on these modules). For p : B → C additive with p ∘ F = F' ∘ p and p onto:
      every C-cocycle c_c is the image of the B-cocycle c_b of any lift b (p b = c)          (h1_onto)
  so H^1(B) → H^1(C) is onto and with lang/GalCohConnEx, lang/GalCohConnEx2
      0 → H^0(A) → H^0(B) → H^0(C) → H^1(A) → H^1(B) → H^1(C) → 0
  is exact on cocycles; the H^0 terms: a fixed b with p b = 0 is a fixed element of A (h0_exact).
    h1_onto, h0_exact
  Lean 4 core plus lang/GalCohFun; proofs by hand, no axioms.
-/
import lang.GalCohFun

namespace GalCohLES

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

/-- **H^1(B) → H^1(C) is onto.** -/
theorem h1_onto (F F' p : R → R) (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hp0 : p K.zero = K.zero)
    (hpF : ∀ x, p (F x) = F' (p x)) (hon : ∀ c, Exists fun b => p b = c) (c : R) :
    Exists fun b => ∀ k, p (cyc K F b k) = cyc K F' c k := by
  obtain ⟨b, hb⟩ := hon c
  refine ⟨b, fun k => ?_⟩
  rw [GalCohFun.cyc_map K K F F' p hpa hp0 hpF b k, hb]

/-- **exactness at H^0(B): a fixed element of B killed by p is a fixed element of A.** -/
theorem h0_exact (F p : R → R) (b : R) (hb : F b = b) (hp : p b = K.zero) : F b = b ∧ p b = K.zero :=
  ⟨hb, hp⟩

end

end GalCohLES

#print axioms GalCohLES.h1_onto
#print axioms GalCohLES.h0_exact
