/-
  ns/DivFree.lean — T37 cycle 1804 (goal G856e): the implicit scheme preserves the divergence-free condition mode by
  mode, over an ordered field. For a mode vector k, weight w ≥ 0, h, ν ≥ 0 and the step (1 + hνw)a' = a + hN
  (EnstStep.Step):
    one_add_ne  1 + d ≠ 0 for d ≥ 0
    div_step    k·a = 0, k·N = 0  ⇒  k·a' = 0
    div_all     k·a_0 = 0 and k·N_t = 0 for all t (Leray-projected force)  ⇒  k·a_t = 0 for all t
  Each approximant satisfies the linear constraint k·a_k = 0 exactly, so every limit of coefficients (TruncCoef,
  DyadicCoef) is divergence-free.
  Lean 4 core plus ns/EnstStep, ns/DyadicSmallGlobal (OrdR, nn_sum_zero).
-/
import ns.EnstStep
import ns.DyadicSmallGlobal

namespace DivFree
open DetChain NSChain DyadicSmallGlobal LibRing FourierGalerkin EnstStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) (h10 : K.one ≠ K.zero)

include h10 in
theorem one_add_ne (d : R) (hd : O.nn d) : K.add K.one d ≠ K.zero := fun e =>
  h10 (nn_sum_zero K O K.one d (RatModel.nn_one' K O.toCone) hd e)

include h10 in
theorem div_step (h ν w : R) (hh : O.nn h) (hν : O.nn ν) (hw : O.nn w) (k a a' N : V3 R)
    (s : Step K h ν w a' a N) (ka : dot3 K k a = K.zero) (kN : dot3 K k N = K.zero) : dot3 K k a' = K.zero := by
  have sx : K.mul (K.add K.one (K.mul (K.mul h ν) w)) a'.x = K.add a.x (K.mul h N.x) := s.1
  have sy : K.mul (K.add K.one (K.mul (K.mul h ν) w)) a'.y = K.add a.y (K.mul h N.y) := s.2.1
  have sz : K.mul (K.add K.one (K.mul (K.mul h ν) w)) a'.z = K.add a.z (K.mul h N.z) := s.2.2
  have ka' : K.add (K.add (K.mul k.x a.x) (K.mul k.y a.y)) (K.mul k.z a.z) = K.zero := ka
  have kN' : K.add (K.add (K.mul k.x N.x) (K.mul k.y N.y)) (K.mul k.z N.z) = K.zero := kN
  have e : K.mul (K.add K.one (K.mul (K.mul h ν) w)) (dot3 K k a') = K.zero := by
    calc K.mul (K.add K.one (K.mul (K.mul h ν) w)) (dot3 K k a')
        = K.add (K.add (K.mul k.x (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a'.x))
            (K.mul k.y (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a'.y)))
            (K.mul k.z (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a'.z)) := by
          show K.mul (K.add K.one (K.mul (K.mul h ν) w)) (K.add (K.add (K.mul k.x a'.x) (K.mul k.y a'.y)) (K.mul k.z a'.z)) = _
          lib_ring
      _ = K.add (K.add (K.mul k.x (K.add a.x (K.mul h N.x))) (K.mul k.y (K.add a.y (K.mul h N.y))))
            (K.mul k.z (K.add a.z (K.mul h N.z))) := by rw [sx, sy, sz]
      _ = K.add (K.add (K.add (K.mul k.x a.x) (K.mul k.y a.y)) (K.mul k.z a.z))
            (K.mul h (K.add (K.add (K.mul k.x N.x) (K.mul k.y N.y)) (K.mul k.z N.z))) := by lib_ring
      _ = K.zero := by rw [ka', kN']; lib_ring
  cases O.noZD _ _ e with
  | inl c => exact absurd c (one_add_ne K O h10 _ (O.nn_mul _ _ (O.nn_mul _ _ hh hν) hw))
  | inr d => exact d

include h10 in
theorem div_all (h ν w : R) (hh : O.nn h) (hν : O.nn ν) (hw : O.nn w) (k : V3 R) (a N : Nat → V3 R)
    (s : ∀ t, Step K h ν w (a (t + 1)) (a t) (N t)) (k0 : dot3 K k (a 0) = K.zero)
    (kN : ∀ t, dot3 K k (N t) = K.zero) : ∀ t, dot3 K k (a t) = K.zero
  | 0 => k0
  | t + 1 => div_step K O h10 h ν w hh hν hw k (a t) (a (t + 1)) (N t) (s t) (div_all h ν w hh hν hw k a N s k0 kN t) (kN t)

end Gen
end DivFree

#print axioms DivFree.one_add_ne
#print axioms DivFree.div_step
#print axioms DivFree.div_all
