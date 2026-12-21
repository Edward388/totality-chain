/-
  lib/PtMonicProd.lean — T46 shared library: monic polynomials in the polynomial ring Pt K of
  lib/PolyCRing, over any commutative ring with 1 ≠ 0 and decidable equality (no domain hypothesis):
    Monic d g            g has top coefficient 1 at index d
    monic_mul            Monic d g, Monic e h  ⇒  Monic (e + d) (g h)
    monic_linT           x − a is monic of degree 1
    monic_prodLin        Π_{a ∈ l} (x − a) is monic of degree |l|
    monic_one            1 is monic of degree 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtRemLin

namespace LibPtMonicProd
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor
  LibPtRoots LibPtDeg LibPtDivUnique LibPtRemLin

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- g is monic of degree d. -/
def Monic (d : Nat) (g : Pt K) : Prop := cf K g.1 d = K.one ∧ ∀ j, d < j → cf K g.1 j = K.zero

/-- **Products of monic polynomials are monic.** -/
theorem monic_mul (h10 : K.one ≠ K.zero) (d e : Nat) (g h : Pt K) (hg : Monic K d g) (hh : Monic K e h) :
    Monic K (e + d) ((polyR K).mul g h) := by
  have lg := len_monic K h10 g d hg.1 hg.2
  have lh := len_monic K h10 h e hh.1 hh.2
  refine ⟨?_, fun j hj => cf_mul_above K g h d e lg lh j hj⟩
  rw [cf_mul_top K g h d e lg lh, hg.1, hh.1]; lib_ring

theorem monic_linT (a : R) : Monic K 1 (linT K a) := ⟨linT_top K a, linT_above K a⟩

theorem monic_one : Monic K 0 (polyR K).one := by
  refine ⟨?_, fun j hj => ?_⟩
  · show cf K (emb K [K.one]).1 0 = K.one
    rw [val_emb]; rfl
  · show cf K (emb K [K.one]).1 j = K.zero
    rw [val_emb]
    cases j with
    | zero => exact absurd hj (Nat.lt_irrefl _)
    | succ j => rfl

/-- **Π (x − a) is monic of degree |l|.** -/
theorem monic_prodLin (h10 : K.one ≠ K.zero) : ∀ l : List R, Monic K l.length (prodLin K l)
  | [] => monic_one K
  | a :: l => monic_mul K h10 1 l.length (linT K a) (prodLin K l) (monic_linT K a) (monic_prodLin h10 l)

end LibPtMonicProd

#print axioms LibPtMonicProd.monic_mul
#print axioms LibPtMonicProd.monic_linT
#print axioms LibPtMonicProd.monic_one
#print axioms LibPtMonicProd.monic_prodLin
