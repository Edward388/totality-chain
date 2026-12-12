/-
  lib/PtCG.lean — T46 shared library: the Clebsch–Gordan rule for the characters U_n of SU(2), as
  equalities in the polynomial ring Pt K of lib/PolyCRing:
    usumT d N            Σ_(k < N) U_(d+2k)
    emb_usum             the list sum of lib/ChebCG in normal form
    Ut_one               U_1 = 2x
    fusion_half          U_1 U_(n+1) = U_(n+2) + U_n           (spin 1/2 fusion rule)
    cg_T                 U_a U_(a+d) = Σ_(k ≤ a) U_(d+2k)        (V_a ⊗ V_(a+d) = ⊕ V_(d+2k))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtCompMonic
import lib.ChebCG

namespace LibPtCG
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtCheb LibChebU
  LibChebCG LibPolyCRingDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Σ_(k < N) U_(d+2k) in Pt K. -/
def usumT (d : Nat) : Nat → Pt K
  | 0 => (polyR K).zero
  | N + 1 => (polyR K).add (Ut K d) (usumT (d + 2) N)

theorem emb_usum : ∀ (N d : Nat), emb K (usum K d N) = usumT K d N
  | 0, _ => rfl
  | N + 1, d => by
    show emb K (addP K (chU K d) (usum K (d + 2) N)) = (polyR K).add (Ut K d) (usumT K (d + 2) N)
    rw [emb_add, emb_usum N (d + 2)]; rfl

theorem Ut_one : Ut K 1 = (polyR K).mul (Xp K) (twoT K) := by
  show emb K [K.zero, LibChebPoly.two K] = _
  rw [emb_cons0, emb_two]; rfl

/-- **Spin 1/2 fusion: U_1 U_(n+1) = U_(n+2) + U_n.** -/
theorem fusion_half (n : Nat) : (polyR K).mul (Ut K 1) (Ut K (n + 1)) = (polyR K).add (Ut K (n + 2)) (Ut K n) := by
  rw [Ut_one, Ut_rec]; lib_ring

/-- **Clebsch–Gordan in Pt K.** -/
theorem cg_T (a d : Nat) : (polyR K).mul (Ut K a) (Ut K (a + d)) = usumT K d (a + 1) := by
  show (polyR K).mul (emb K (chU K a)) (emb K (chU K (a + d))) = _
  rw [← emb_mul, ← emb_usum]
  exact emb_ext K _ _ (cg_sum K a d)

end LibPtCG

#print axioms LibPtCG.emb_usum
#print axioms LibPtCG.Ut_one
#print axioms LibPtCG.fusion_half
#print axioms LibPtCG.cg_T
