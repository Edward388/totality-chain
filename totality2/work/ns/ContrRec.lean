/-
  ns/ContrRec.lean — T37 cycle 1832 (goal G858a, piece 3): a contracting recursion with a source is bounded
  uniformly in n, over an ordered ring. If r, d, c, s ≥ 0 with r + d = 1 and c·d = 1 (c = 1/(1 − r)), and
  x_{n+1} ≤ r·x_n + s, then
    contr_inv   r·X + s + d·x_0 = X   for X = x_0 + s·c
    contr_rec   x_n ≤ x_0 + s·c   for every n
  — with r = (1 + k)ρ² (ρ the DampContract ratio) and s the step-size defect (1 + k)k³C this bounds the step-size
  error by x_0 + (1 + k)k³C/(1 − r) for all times, instead of gⁿ·n·(…) (ErrRec, StepCauchy).
  Lean 4 core plus ns/EnstGlobal (OrdR, le_mul_nn, lib_ring).
-/
import ns.EnstGlobal

namespace ContrRec
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem contr_inv (r d c s x0 : R) (hr : K.add r d = K.one) (hc : K.mul c d = K.one) :
    K.add (K.add (K.mul r (K.add x0 (K.mul s c))) s) (K.mul d x0) = K.add x0 (K.mul s c) := by
  have e1 : K.add (K.add (K.mul r (K.add x0 (K.mul s c))) s) (K.mul d x0)
      = K.add (K.add x0 (K.mul s c)) (K.add (K.mul (K.add (K.add r d) (K.neg K.one)) (K.add x0 (K.mul s c)))
          (K.mul s (K.add K.one (K.neg (K.mul c d))))) := by lib_ring
  rw [hr, hc] at e1
  rw [e1]
  lib_ring

theorem contr_rec (r d c s : R) (x : Nat → R) (hr0 : O.nn r) (hd : O.nn d) (hr : K.add r d = K.one)
    (hc : K.mul c d = K.one) (hx0 : O.nn (x 0)) (hs : O.nn s) (hcn : O.nn c)
    (step : ∀ n, Le K O.toCone (x (n + 1)) (K.add (K.mul r (x n)) s)) :
    ∀ n, Le K O.toCone (x n) (K.add (x 0) (K.mul s c))
  | 0 => ⟨K.mul s c, O.nn_mul _ _ hs hcn, rfl⟩
  | n + 1 => by
    have ih := contr_rec r d c s x hr0 hd hr hc hx0 hs hcn step n
    have a := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone r _ _ hr0 ih) (le_refl' K O.toCone s)
    exact le_trans' K O.toCone _ _ _ (step n) (le_trans' K O.toCone _ _ _ a
      ⟨K.mul d (x 0), O.nn_mul _ _ hd hx0, contr_inv K r d c s (x 0) hr hc⟩)

end Gen
end ContrRec

#print axioms ContrRec.contr_inv
#print axioms ContrRec.contr_rec
