/-
  ns/CNHighDamp.lean — T37 G795-P, lemma P5a: Crank–Nicolson damping of high modes for the projected 3D
  Fourier–Galerkin scheme. One CN step a' − a = h(−νw(a' + a) + F) is (1 + q)a' = (1 − q)a + hF with q = hνw, so
      (1 + q)²|a'|² ≤ 2(1 − q)²|a|² + 2h²|F|²                (mode_damp)
  and, for any nonnegative weights V,
      Σ V(1 + q)²|a'|² ≤ 2 Σ V(1 − q)²|a|² + 2h² Σ V|F|²      (sum_damp).
  On modes with q ≥ 1 the factor (1 − q)²/(1 + q)² is < 1 and h²/(1 + q)² ≤ 1/(ν²w²): the high shells are controlled
  by the old state and a negative Sobolev norm of the force, for every datum.

  Lean 4 core plus ns/CNYoung. Proofs by hand.
-/
import ns.CNYoung

namespace CNHighDamp
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN CNYoung

section Gen
variable {R : Type} (K : CRing R)

def CL (p r f h ν w : R) : R :=
  K.add (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add K.one (K.mul h (K.mul ν w)))) (K.mul p p)) (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul h f))) (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul h f))))

def CR (_p r f h ν w : R) : R :=
  K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w)))))) (K.mul r r)) (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul f f))

theorem comp_damp (p r f h ν w : R)
    (st : K.add p (K.neg r) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p r)))) f)) :
    CL K p r f h ν w = CR K p r f h ν w := by
  have z : K.add (K.add p (K.neg r)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p r)))) f))) = K.zero := by
    rw [st]; lib_ring
  unfold CL CR
  calc _ = K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w)))))) (K.mul r r)) (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul f f)))
          (K.mul (K.add (K.add p (K.neg r)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p r)))) f))))
            (K.add (K.mul (K.add K.one (K.mul h (K.mul ν w))) p) (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.mul h f)))) := by lib_ring
    _ = _ := by rw [z]; lib_ring

end Gen

section Cone
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem mode_damp (h ν w : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) :
    Le K P (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add K.one (K.mul h (K.mul ν w)))) (dot3 K a' a'))
      (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w)))))) (dot3 K a a)) (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (dot3 K F F))) := by
  refine ⟨_, d3nn K P (add3 K (smul3 K (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a) (neg3 K (smul3 K h F))), ?_⟩
  have ex := comp_damp K a'.x a.x F.x h ν w st.1
  have ey := comp_damp K a'.y a.y F.y h ν w st.2.1
  have ez := comp_damp K a'.z a.z F.z h ν w st.2.2
  show (K.add (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add K.one (K.mul h (K.mul ν w)))) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))) (K.add (K.add (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a.x) (K.neg (K.mul h F.x))) (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a.x) (K.neg (K.mul h F.x)))) (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a.y) (K.neg (K.mul h F.y))) (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a.y) (K.neg (K.mul h F.y))))) (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a.z) (K.neg (K.mul h F.z))) (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) a.z) (K.neg (K.mul h F.z))))))
    = (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w)))))) (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))) (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.add (K.add (K.mul F.x F.x) (K.mul F.y F.y)) (K.mul F.z F.z))))
  calc _ = K.add (K.add (CL K a'.x a.x F.x h ν w) (CL K a'.y a.y F.y h ν w)) (CL K a'.z a.z F.z h ν w) := by
        unfold CL
        generalize a'.x = p1
        generalize a'.y = p2
        generalize a'.z = p3
        generalize a.x = r1
        generalize a.y = r2
        generalize a.z = r3
        generalize F.x = f1
        generalize F.y = f2
        generalize F.z = f3
        lib_ring
    _ = K.add (K.add (CR K a'.x a.x F.x h ν w) (CR K a'.y a.y F.y h ν w)) (CR K a'.z a.z F.z h ν w) := by rw [ex, ey, ez]
    _ = _ := by
        unfold CR
        generalize a'.x = p1
        generalize a'.y = p2
        generalize a'.z = p3
        generalize a.x = r1
        generalize a.y = r2
        generalize a.z = r3
        generalize F.x = f1
        generalize F.y = f2
        generalize F.z = f3
        lib_ring

theorem sum_damp (h ν : R) (w V : I → R) (hV : ∀ r, P.nn (V r)) (a a' F : I → V3 R)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r)) (l : List I) :
    Le K P (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν (w r)))) (K.add K.one (K.mul h (K.mul ν (w r)))))
        (dot3 K (a' r) (a' r)))) l)
      (K.add (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν (w r)))))
          (K.add K.one (K.neg (K.mul h (K.mul ν (w r))))))) (dot3 K (a r) (a r)))) l)
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (F r) (F r))) l))) := by
  have t := lsum_le2 K P _ _ (fun r => le_mul_nn' K P (V r) _ _ (hV r) (mode_damp K P h ν (w r) (a' r) (a r) (F r) (st r))) l
  have e : ∀ r, K.mul (V r) (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν (w r)))))
        (K.add K.one (K.neg (K.mul h (K.mul ν (w r))))))) (dot3 K (a r) (a r)))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (dot3 K (F r) (F r))))
      = K.add (K.mul (V r) (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν (w r)))))
          (K.add K.one (K.neg (K.mul h (K.mul ν (w r))))))) (dot3 K (a r) (a r))))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul (V r) (dot3 K (F r) (F r)))) := fun r => by
    generalize V r = v
    generalize dot3 K (a r) (a r) = x
    generalize dot3 K (F r) (F r) = y
    generalize w r = u
    lib_ring
  rw [lsum_ext K _ _ e l, lsum_add, lsum_mul_left] at t
  exact t

end Cone
end CNHighDamp

#print axioms CNHighDamp.comp_damp
#print axioms CNHighDamp.mode_damp
#print axioms CNHighDamp.sum_damp
