/-
  lib/CompBridge.lean — T46 shared library: the Taylor shift and the scaling are compositions, and the affine
  law of the resultant in composition form (any commutative ring):
    compP_inner      CEq q q' ⇒ CEq (f ∘ q) (f ∘ q')
    taylor_compP     taylor t f ≡ f ∘ (x + t)
    scaleX_compP     scaleX c f ≡ f ∘ (c x)
    affine_compP     f(ax + b) (= scaleX a (taylor b f)) ≡ f ∘ (ax + b)
    res_affine_comp  Res_n(f ∘ (ax + b), g ∘ (ax + b)) = a^(n m) Res_n(f, g)   (f monic, a unit)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CompLaws
import lib.ResAffine

namespace LibCompBridge
open DetChain LibRing LibDet LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws
  LibTaylorShift LibResScaleX

variable {R : Type} (K : CRing R)

theorem compP_inner (q q' : List R) (h : CEq K q q') : ∀ f : List R, CEq K (compP K q f) (compP K q' f)
  | [] => fun _ => rfl
  | c :: f => fun j => by
    rw [cf_compP_cons, cf_compP_cons, cf_mulP_congr K q q' _ _ h (compP_inner q q' h f)]

theorem cf_mulP_lin (t s : R) (X : List R) (j : Nat) :
    cf K (mulP K [t, s] X) j = K.add (K.mul t (cf K X j)) (cf K (K.zero :: mulC K s X) j) := by
  show cf K (addP K (mulC K t X) (K.zero :: mulP K [s] X)) j = _
  rw [cf_addP, cf_mulC]
  cases j with
  | zero => rfl
  | succ j => show K.add _ (cf K (mulP K [s] X) j) = K.add _ (cf K (mulC K s X) j); rw [cf_mulP_single, cf_mulC]

theorem taylor_compP (t : R) : ∀ f : List R, CEq K (taylor K t f) (compP K [t, K.one] f)
  | [] => fun _ => rfl
  | a :: p => fun j => by
    rw [LibTaylorLin.cf_taylor_cons, cf_compP_cons, cf_mulP_lin]
    cases j with
    | zero => show K.add _ (K.add K.zero (K.mul t (cf K (taylor K t p) 0))) = K.add _ (K.add (K.mul t (cf K (compP K [t, K.one] p) 0)) K.zero)
              rw [taylor_compP t p 0]; lib_ring
    | succ j =>
      show K.add _ (K.add (cf K (taylor K t p) j) (K.mul t (cf K (taylor K t p) (j + 1))))
        = K.add _ (K.add (K.mul t (cf K (compP K [t, K.one] p) (j + 1))) (cf K (mulC K K.one (compP K [t, K.one] p)) j))
      rw [cf_mulC, taylor_compP t p j, taylor_compP t p (j + 1)]; lib_ring

theorem scaleX_compP (c : R) : ∀ f : List R, CEq K (scaleX K c f) (compP K [K.zero, c] f)
  | [] => fun _ => rfl
  | a :: p => fun j => by
    rw [cf_compP_cons, cf_mulP_lin]
    cases j with
    | zero => show a = K.add a (K.add (K.mul K.zero _) K.zero); lib_ring
    | succ j =>
      show cf K (mulC K c (scaleX K c p)) j = K.add K.zero (K.add (K.mul K.zero _) (cf K (mulC K c (compP K [K.zero, c] p)) j))
      rw [cf_mulC, cf_mulC, scaleX_compP c p j]; lib_ring

theorem inner_affine (a b : R) : CEq K (compP K [K.zero, a] [b, K.one]) [b, a] := fun j => by
  have e : compP K [K.zero, a] [b, K.one]
      = [K.add b (K.add (K.mul K.zero (K.add K.one K.zero)) K.zero),
         K.add (K.mul K.zero K.zero) (K.add (K.mul a (K.add K.one K.zero)) K.zero), K.mul a K.zero] := rfl
  rw [e]
  cases j with
  | zero => show K.add b (K.add (K.mul K.zero (K.add K.one K.zero)) K.zero) = b; lib_ring
  | succ j =>
    cases j with
    | zero => show K.add (K.mul K.zero K.zero) (K.add (K.mul a (K.add K.one K.zero)) K.zero) = a; lib_ring
    | succ j =>
      cases j with
      | zero => show K.mul a K.zero = K.zero; lib_ring
      | succ j => rfl

/-- **f(ax + b) ≡ f ∘ (ax + b).** -/
theorem affine_compP (a b : R) (f : List R) : CEq K (scaleX K a (taylor K b f)) (compP K [b, a] f) := fun j => by
  rw [scaleX_compP K a _ j, compP_ceq K _ _ _ (taylor_compP K b f) j, compP_assoc,
    compP_inner K _ _ (inner_affine K a b) f j]

/-- **Res_n(f ∘ (ax + b), g ∘ (ax + b)) = a^(n(m'+1)) Res_n(f, g)**, f monic of degree m' + 1, a unit. -/
theorem res_affine_comp (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (a u b : R) (hu : K.mul a u = K.one) :
    det K (n + (m' + 1)) (sylv K n (compP K [b, a] f) (compP K [b, a] g))
      = K.mul (pw K a (n * (m' + 1))) (det K (n + (m' + 1)) (sylv K n f g)) := by
  rw [← LibResAffine.res_affine K n m' f g hf hm hg a u b hu]
  exact det_ext K _ _ _ (fun i k _ _ =>
    ((LibDerTaylor.sylv_ceq_f K n _ _ _ (fun j => (affine_compP K a b f j).symm) i k).trans
      (LibResRepeated.sylv_ceq K n _ _ _ (fun j => (affine_compP K a b g j).symm) i k)))

end LibCompBridge

#print axioms LibCompBridge.compP_inner
#print axioms LibCompBridge.cf_mulP_lin
#print axioms LibCompBridge.taylor_compP
#print axioms LibCompBridge.scaleX_compP
#print axioms LibCompBridge.inner_affine
#print axioms LibCompBridge.affine_compP
#print axioms LibCompBridge.res_affine_comp
