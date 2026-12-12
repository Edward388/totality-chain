/-
  ns/CNDampEps.lean — T37 G795-P, lemma P5c-a: the CN damping inequality with a Young parameter instead of the factor 2.
  One CN step a' − a = h(−νw(a' + a) + F) is (1 + q)a' = (1 − q)a + hF (q = hνw); for ε, η ≥ 0 with εη = 1:
      (1 + q)²|a'|² ≤ (1 + ε)(1 − q)²|a|² + (1 + η)h²|F|²
  (the gap is ε|(1 − q)a − η hF|²). Since (1 − q)² ≤ (1 + q)² for q ≥ 0, the old state enters with factor 1 + ε per step:
  over N consecutive bad steps the growth is (1 + ε)^N instead of 2^N, so a choice ε ≈ 1/N keeps it bounded
  (the amplification step (4) of the P5c plan).
    comp_eps   one component, exact identity with the two vanishing defects
    mode_eps   the inequality for a vector mode

  Lean 4 core plus ns/CNHighDamp. Proofs by hand.
-/
import ns.CNHighDamp

namespace CNDampEps
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN CNYoung

variable {R : Type} (K : CRing R) (P : Cone K)

theorem comp_eps (p r f h ν w ε η : R) (hεη : K.mul ε η = K.one)
    (st : K.add p (K.neg r) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p r)))) f)) :
    K.add (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add K.one (K.mul h (K.mul ν w)))) (K.mul p p))
        (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul η (K.mul h f))))
          (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul η (K.mul h f))))))
      = K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w))))) (K.mul r r)))
          (K.mul (K.add K.one η) (K.mul (K.mul h h) (K.mul f f))) := by
  have z : K.add (K.add p (K.neg r)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p r)))) f))) = K.zero := by
    rw [st]; lib_ring
  have e : K.add (K.mul ε η) (K.neg K.one) = K.zero := by rw [hεη]; lib_ring
  generalize hz : K.add (K.add p (K.neg r)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p r)))) f))) = Z at z
  -- p(1 + q) = (1 − q)r + hf + Z
  have hp : K.mul (K.add K.one (K.mul h (K.mul ν w))) p
      = K.add (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.mul h f)) Z := by
    rw [← hz]; lib_ring
  calc _ = K.add (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν w))) p) (K.mul (K.add K.one (K.mul h (K.mul ν w))) p))
          (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul η (K.mul h f))))
            (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul η (K.mul h f)))))) := by lib_ring
    _ = K.add (K.mul (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.mul h f)) Z)
            (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.mul h f)) Z))
          (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul η (K.mul h f))))
            (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.neg (K.mul η (K.mul h f)))))) := by rw [hp]
    _ = K.add (K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w))))) (K.mul r r)))
            (K.mul (K.add K.one η) (K.mul (K.mul h h) (K.mul f f))))
          (K.add (K.mul Z (K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r) (K.mul h f))) Z) K.zero))
            (K.mul (K.add (K.mul ε η) (K.neg K.one)) (K.add (K.mul (K.mul (K.add K.one K.one) (K.neg (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) r))) (K.mul h f))
              (K.mul η (K.mul (K.mul h f) (K.mul h f)))))) := by lib_ring
    _ = _ := by rw [e, z]; lib_ring

theorem mode_eps (h ν w ε η : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) (hεη : K.mul ε η = K.one) (hε : P.nn ε) :
    Le K P (K.mul (K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add K.one (K.mul h (K.mul ν w)))) (dot3 K a' a'))
      (K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add K.one (K.neg (K.mul h (K.mul ν w))))) (dot3 K a a)))
        (K.mul (K.add K.one η) (K.mul (K.mul h h) (dot3 K F F)))) := by
  have ex := comp_eps K a'.x a.x F.x h ν w ε η hεη st.1
  have ey := comp_eps K a'.y a.y F.y h ν w ε η hεη st.2.1
  have ez := comp_eps K a'.z a.z F.z h ν w ε η hεη st.2.2
  generalize K.mul h (K.mul ν w) = q at ex ey ez ⊢
  refine ⟨K.add (K.add
      (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.x) (K.neg (K.mul η (K.mul h F.x)))) (K.add (K.mul (K.add K.one (K.neg q)) a.x) (K.neg (K.mul η (K.mul h F.x))))))
      (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.y) (K.neg (K.mul η (K.mul h F.y)))) (K.add (K.mul (K.add K.one (K.neg q)) a.y) (K.neg (K.mul η (K.mul h F.y)))))))
      (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.z) (K.neg (K.mul η (K.mul h F.z)))) (K.add (K.mul (K.add K.one (K.neg q)) a.z) (K.neg (K.mul η (K.mul h F.z)))))),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ hε (P.nn_sq _)) (P.nn_mul _ _ hε (P.nn_sq _))) (P.nn_mul _ _ hε (P.nn_sq _)), ?_⟩
  show K.add (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))) _
    = K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg q)) (K.add K.one (K.neg q))) (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))))
        (K.mul (K.add K.one η) (K.mul (K.mul h h) (K.add (K.add (K.mul F.x F.x) (K.mul F.y F.y)) (K.mul F.z F.z))))
  calc _ = K.add (K.add
        (K.add (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.mul a'.x a'.x))
          (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.x) (K.neg (K.mul η (K.mul h F.x)))) (K.add (K.mul (K.add K.one (K.neg q)) a.x) (K.neg (K.mul η (K.mul h F.x)))))))
        (K.add (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.mul a'.y a'.y))
          (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.y) (K.neg (K.mul η (K.mul h F.y)))) (K.add (K.mul (K.add K.one (K.neg q)) a.y) (K.neg (K.mul η (K.mul h F.y))))))))
        (K.add (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.mul a'.z a'.z))
          (K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.z) (K.neg (K.mul η (K.mul h F.z)))) (K.add (K.mul (K.add K.one (K.neg q)) a.z) (K.neg (K.mul η (K.mul h F.z))))))) := by
          generalize K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.x) (K.neg (K.mul η (K.mul h F.x)))) (K.add (K.mul (K.add K.one (K.neg q)) a.x) (K.neg (K.mul η (K.mul h F.x))))) = gx
          generalize K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.y) (K.neg (K.mul η (K.mul h F.y)))) (K.add (K.mul (K.add K.one (K.neg q)) a.y) (K.neg (K.mul η (K.mul h F.y))))) = gy
          generalize K.mul ε (K.mul (K.add (K.mul (K.add K.one (K.neg q)) a.z) (K.neg (K.mul η (K.mul h F.z)))) (K.add (K.mul (K.add K.one (K.neg q)) a.z) (K.neg (K.mul η (K.mul h F.z))))) = gz
          lib_ring
    _ = K.add (K.add
        (K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg q)) (K.add K.one (K.neg q))) (K.mul a.x a.x)))
          (K.mul (K.add K.one η) (K.mul (K.mul h h) (K.mul F.x F.x))))
        (K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg q)) (K.add K.one (K.neg q))) (K.mul a.y a.y)))
          (K.mul (K.add K.one η) (K.mul (K.mul h h) (K.mul F.y F.y)))))
        (K.add (K.mul (K.add K.one ε) (K.mul (K.mul (K.add K.one (K.neg q)) (K.add K.one (K.neg q))) (K.mul a.z a.z)))
          (K.mul (K.add K.one η) (K.mul (K.mul h h) (K.mul F.z F.z)))) := by rw [ex, ey, ez]
    _ = _ := by lib_ring

end CNDampEps

#print axioms CNDampEps.comp_eps
#print axioms CNDampEps.mode_eps
