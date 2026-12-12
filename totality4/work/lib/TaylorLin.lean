/-
  lib/TaylorLin.lean — T46 shared library: the Taylor shift (lib/TaylorShift) is linear and composes,
  coefficientwise (CEq of lib/ResCoprime), over any commutative ring.
    taylor_add      taylor s (p + q) ≡ taylor s p + taylor s q
    taylor_mulC     taylor s (c p) ≡ c · taylor s p
    taylor_zero     taylor 0 p ≡ p
    taylor_comp     taylor s (taylor t f) ≡ taylor (s + t) f
    taylor_inv      taylor (−t) (taylor t f) ≡ f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TaylorShift
import lib.ResCoprime

namespace LibTaylorLin
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibTaylorShift LibResCoprime

variable {R : Type} (K : CRing R)

/-- One coefficient of taylor s (a :: p), with T = taylor s p. -/
theorem cf_taylor_cons (s a : R) (p : List R) (c : Nat) :
    cf K (taylor K s (a :: p)) c
      = K.add (cf K [a] c) (K.add (cf K (K.zero :: taylor K s p) c) (K.mul s (cf K (taylor K s p) c))) := by
  show cf K (addP K [a] (addP K (K.zero :: taylor K s p) (mulC K s (taylor K s p)))) c = _
  rw [cf_addP, cf_addP, cf_mulC]

theorem taylor_add (s : R) : ∀ p q : List R, CEq K (taylor K s (addP K p q)) (addP K (taylor K s p) (taylor K s q))
  | [], q => fun c => by show cf K (taylor K s q) c = cf K (addP K [] (taylor K s q)) c; rfl
  | a :: p, [] => fun c => by
    show cf K (taylor K s (a :: p)) c = cf K (addP K (taylor K s (a :: p)) []) c
    rw [cf_addP]; show _ = K.add _ K.zero; lib_ring
  | a :: p, b :: q => fun c => by
    show cf K (taylor K s (K.add a b :: addP K p q)) c = _
    rw [cf_taylor_cons, cf_addP, cf_taylor_cons, cf_taylor_cons, taylor_add s p q c]
    cases c with
    | zero =>
      show K.add (K.add a b) (K.add K.zero _) = K.add (K.add a (K.add K.zero _)) (K.add b (K.add K.zero _))
      rw [cf_addP]; lib_ring
    | succ c =>
      show K.add K.zero (K.add (cf K (taylor K s (addP K p q)) c) _)
        = K.add (K.add K.zero (K.add (cf K (taylor K s p) c) _)) (K.add K.zero (K.add (cf K (taylor K s q) c) _))
      rw [taylor_add s p q c, cf_addP, cf_addP]; lib_ring

theorem taylor_mulC (s c0 : R) : ∀ p : List R, CEq K (taylor K s (mulC K c0 p)) (mulC K c0 (taylor K s p))
  | [] => fun _ => by show K.zero = cf K (mulC K c0 []) _; rfl
  | a :: p => fun c => by
    show cf K (taylor K s (K.mul c0 a :: mulC K c0 p)) c = _
    rw [cf_taylor_cons, cf_mulC, cf_taylor_cons]
    cases c with
    | zero => show K.add (K.mul c0 a) (K.add K.zero _) = K.mul c0 (K.add a (K.add K.zero _)); rw [taylor_mulC s c0 p 0, cf_mulC]; lib_ring
    | succ c =>
      show K.add K.zero (K.add (cf K (taylor K s (mulC K c0 p)) c) _) = K.mul c0 (K.add K.zero (K.add (cf K (taylor K s p) c) _))
      rw [taylor_mulC s c0 p c, taylor_mulC s c0 p (c + 1), cf_mulC, cf_mulC]; lib_ring

theorem taylor_zero : ∀ p : List R, CEq K (taylor K K.zero p) p
  | [] => fun _ => rfl
  | a :: p => fun c => by
    rw [cf_taylor_cons]
    cases c with
    | zero => show K.add a (K.add K.zero (K.mul K.zero _)) = a; lib_ring
    | succ c => show K.add K.zero (K.add (cf K (taylor K K.zero p) c) (K.mul K.zero _)) = cf K p c; rw [taylor_zero p c]; lib_ring

/-- **taylor s ∘ taylor t ≡ taylor (s + t).** -/
theorem taylor_comp (s t : R) : ∀ f : List R, CEq K (taylor K s (taylor K t f)) (taylor K (K.add s t) f)
  | [] => fun _ => rfl
  | a :: f => fun c => by
    show cf K (taylor K s (addP K [a] (addP K (K.zero :: taylor K t f) (mulC K t (taylor K t f))))) c = _
    rw [taylor_add, cf_addP, taylor_add, cf_addP, taylor_mulC, cf_mulC, cf_taylor_cons, cf_taylor_cons K s K.zero,
      cf_taylor_cons]
    cases c with
    | zero =>
      show K.add (K.add a (K.add K.zero (K.mul s K.zero))) (K.add (K.add K.zero (K.add K.zero (K.mul s _))) (K.mul t _))
        = K.add a (K.add K.zero (K.mul (K.add s t) _))
      rw [taylor_comp s t f 0]; lib_ring
    | succ c =>
      show K.add (K.add K.zero (K.add K.zero (K.mul s K.zero)))
          (K.add (K.add K.zero (K.add (cf K (taylor K s (taylor K t f)) c) (K.mul s _))) (K.mul t _))
        = K.add K.zero (K.add (cf K (taylor K (K.add s t) f) c) (K.mul (K.add s t) _))
      rw [taylor_comp s t f c, taylor_comp s t f (c + 1)]; lib_ring

theorem taylor_inv (t : R) (f : List R) : CEq K (taylor K (K.neg t) (taylor K t f)) f := fun c => by
  rw [taylor_comp, show K.add (K.neg t) t = K.zero by lib_ring, taylor_zero]

end LibTaylorLin

#print axioms LibTaylorLin.cf_taylor_cons
#print axioms LibTaylorLin.taylor_add
#print axioms LibTaylorLin.taylor_mulC
#print axioms LibTaylorLin.taylor_zero
#print axioms LibTaylorLin.taylor_comp
#print axioms LibTaylorLin.taylor_inv
