/-
  lib/PtCompMonic.lean — T46 shared library: composition of monic polynomials in the polynomial ring Pt K
  of lib/PolyCRing (any commutative ring with 1 ≠ 0 and decidable equality):
    monic_add_const      adding a constant keeps a monic polynomial of positive degree monic
    monic_tail           c + x p monic of degree n+1  ⇒  p monic of degree n
    compT_cons           (c + x p) ∘ q = c + q (p ∘ q)
    comp_monic           f monic of degree n, q monic of degree m+1  ⇒  f ∘ q monic of degree (m+1) n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtIrredSmall

namespace LibPtCompMonic
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtComp LibPtFactor
  LibPtDivMonic LibPtMonicProd

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem monic_add_const (k : Nat) (c : R) (P : Pt K) (hP : Monic K (k + 1) P) :
    Monic K (k + 1) ((polyR K).add (Cp K c) P) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [cf_addT, cf_CT, hP.1]; show K.add K.zero K.one = K.one; lib_ring
  · cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j => rw [cf_addT, cf_CT, hP.2 (j + 1) hj]; show K.add K.zero K.zero = K.zero; lib_ring

theorem monic_tail (c : R) (p : List R) (n : Nat) (h : Monic K (n + 1) (emb K (c :: p))) : Monic K n (emb K p) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [val_emb]; have e := h.1; rw [val_emb] at e; exact e
  · rw [val_emb]; have e := h.2 (j + 1) (Nat.succ_lt_succ hj); rw [val_emb] at e; exact e

theorem compT_cons (q : Pt K) (c : R) (p : List R) :
    compT K q (emb K (c :: p)) = (polyR K).add (Cp K c) ((polyR K).mul q (compT K q (emb K p))) := by
  rw [emb_cons, compT_add, compT_C, compT_mul, compT_X]

/-- **Composition of monic polynomials.** -/
theorem comp_monic (h10 : K.one ≠ K.zero) (q : Pt K) (m : Nat) (hq : Monic K (m + 1) q) :
    ∀ (l : List R) (n : Nat), Monic K n (emb K l) → Monic K ((m + 1) * n) (compT K q (emb K l))
  | [], n, h => absurd (h.1.symm.trans (by rw [val_emb]; rfl)) h10
  | c :: p, 0, h => by
    have e1 : emb K (c :: p) = (polyR K).one := emb_ext K _ _ (fun j => by
      cases j with
      | zero => have e := h.1; rw [val_emb] at e; exact e
      | succ j => have e := h.2 (j + 1) (Nat.succ_pos j); rw [val_emb] at e; exact e)
    rw [e1, compT_one]; exact monic_one K
  | c :: p, n + 1, h => by
    rw [compT_cons]
    exact monic_add_const K ((m + 1) * n + m) c _
      (monic_mul K h10 (m + 1) ((m + 1) * n) q _ hq (comp_monic h10 q m hq p n (monic_tail K c p n h)))

end LibPtCompMonic

#print axioms LibPtCompMonic.monic_add_const
#print axioms LibPtCompMonic.monic_tail
#print axioms LibPtCompMonic.compT_cons
#print axioms LibPtCompMonic.comp_monic
