/-
  ym/RingAnti — T45, CL1-b3 (Band0, region of BandP, step 47m-15i): the antiperiodic chain against the periodic one, as forms.
  fr m a N = Σ_{t ≤ N} ((a_{t+1} − a_t)² + m a_t²) is the form of a chain of N + 1 sites (ym/RingDet).
    green    if s_0 = 0 and s_{t+2} + s_t = (2 + m) s_{t+1}, then fr(a + c s) = fr(a) + 2 c (a_{N+1} (s_{N+1} − s_N) − a_0 s_1) + c² s_{N+1} (s_{N+1} − s_N)
    anti     so for the periodic a (a_{N+1} = a_0) and s_{N+1} = −2 the function a + a_0 s is antiperiodic, and **fr(a + a_0 s) = fr(a) − 2 s_1 a_0²**
    first    **a_0² dt ≤ v_{N+1} fr(a)** for the periodic a, dt the determinant of the chain, v_{N+1} ≥ 1 its minor
    mode     together: with w = 4 / v_{N+1} and d = v_{N+1} / dt the moved antiperiodic form is the periodic one plus w a_0², a_0² ≤ d fr(a) and **w d = 4 / dt**
  So one mode costs exactly the factor 1 + 4/dt = (dt + 4)/dt in ym/PivFun.ratio, the factor of ym/TwBox.ratio with τ = 4.  The sum over the modes of a slice is not
  treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingPos
import ym.PivFun

namespace RingAnti

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussLoss (tw dt)
open RingDet (fr vv pp Pl pv sqs)

section
variable (m : Q) (a s : Nat → Q) (c : Q) (s0 : s 0 = ratR.zero) (hs : ∀ t, s (t + 2) = ratR.add (ratR.mul (ratR.add (tw ratR) m) (s (t + 1))) (ratR.neg (s t)))

include s0 hs in
/-- **the moved chain** -/
theorem green : ∀ N, fr ratR m (fun t => ratR.add (a t) (ratR.mul c (s t))) N = ratR.add (fr ratR m a N)
    (ratR.add (ratR.mul (ratR.add c c) (ratR.add (ratR.mul (a (N + 1)) (ratR.add (s (N + 1)) (ratR.neg (s N)))) (ratR.neg (ratR.mul (a 0) (s 1)))))
      (ratR.mul (ratR.mul c c) (ratR.mul (s (N + 1)) (ratR.add (s (N + 1)) (ratR.neg (s N))))))
  | 0 => by
    show ratR.add (ratR.mul (ratR.add (ratR.add (a 1) (ratR.mul c (s 1))) (ratR.neg (ratR.add (a 0) (ratR.mul c (s 0))))) (ratR.add (ratR.add (a 1) (ratR.mul c (s 1))) (ratR.neg (ratR.add (a 0) (ratR.mul c (s 0))))))
        (ratR.mul m (ratR.mul (ratR.add (a 0) (ratR.mul c (s 0))) (ratR.add (a 0) (ratR.mul c (s 0))))) =
      ratR.add (ratR.add (ratR.mul (ratR.add (a 1) (ratR.neg (a 0))) (ratR.add (a 1) (ratR.neg (a 0)))) (ratR.mul m (ratR.mul (a 0) (a 0))))
        (ratR.add (ratR.mul (ratR.add c c) (ratR.add (ratR.mul (a 1) (ratR.add (s 1) (ratR.neg (s 0)))) (ratR.neg (ratR.mul (a 0) (s 1))))) (ratR.mul (ratR.mul c c) (ratR.mul (s 1) (ratR.add (s 1) (ratR.neg (s 0))))))
    rw [s0]
    lib_ring
  | N + 1 => by
    show ratR.add (fr ratR m (fun t => ratR.add (a t) (ratR.mul c (s t))) N)
        (ratR.add (ratR.mul (ratR.add (ratR.add (a (N + 2)) (ratR.mul c (s (N + 2)))) (ratR.neg (ratR.add (a (N + 1)) (ratR.mul c (s (N + 1)))))) (ratR.add (ratR.add (a (N + 2)) (ratR.mul c (s (N + 2)))) (ratR.neg (ratR.add (a (N + 1)) (ratR.mul c (s (N + 1)))))))
          (ratR.mul m (ratR.mul (ratR.add (a (N + 1)) (ratR.mul c (s (N + 1)))) (ratR.add (a (N + 1)) (ratR.mul c (s (N + 1))))))) =
      ratR.add (ratR.add (fr ratR m a N) (ratR.add (ratR.mul (ratR.add (a (N + 2)) (ratR.neg (a (N + 1)))) (ratR.add (a (N + 2)) (ratR.neg (a (N + 1))))) (ratR.mul m (ratR.mul (a (N + 1)) (a (N + 1))))))
        (ratR.add (ratR.mul (ratR.add c c) (ratR.add (ratR.mul (a (N + 2)) (ratR.add (s (N + 2)) (ratR.neg (s (N + 1))))) (ratR.neg (ratR.mul (a 0) (s 1)))))
          (ratR.mul (ratR.mul c c) (ratR.mul (s (N + 2)) (ratR.add (s (N + 2)) (ratR.neg (s (N + 1)))))))
    rw [green N, hs N]
    generalize fr ratR m a N = F
    generalize a (N + 2) = a2
    generalize a (N + 1) = a1
    generalize s (N + 1) = x1
    generalize s N = x0
    generalize s 1 = y
    generalize a 0 = z
    unfold tw
    lib_ring

include s0 hs in
/-- **the antiperiodic form at the moved point** -/
theorem anti (N : Nat) (h2 : s (N + 1) = ratR.neg (tw ratR)) (hp : a (N + 1) = a 0) :
    fr ratR m (fun t => ratR.add (a t) (ratR.mul (a 0) (s t))) N = ratR.add (fr ratR m a N) (ratR.mul (ratR.neg (ratR.mul (tw ratR) (s 1))) (ratR.mul (a 0) (a 0))) ∧
    ratR.add (a (N + 1)) (ratR.mul (a 0) (s (N + 1))) = ratR.neg (a 0) := by
  constructor
  · rw [green m a s (a 0) s0 hs N, h2, hp]
    generalize fr ratR m a N = F
    generalize s N = x0
    generalize s 1 = y
    generalize a 0 = z
    unfold tw
    lib_ring
  · rw [h2, hp]
    generalize a 0 = z
    unfold tw
    lib_ring
end

theorem sqs_nn (x : Q) (r a : Nat → Q) (h : ∀ k, ratO.le ratR.zero (pv ratR x r k)) : ∀ N, ratO.le ratR.zero (sqs ratR x r a N)
  | 0 => ratO.le_refl _
  | k + 1 => nn_add ratR ratO _ _ (sqs_nn x r a h k) (ratO.mul_nonneg _ _ (h k) (TwistGap.sq0 ratR ratO _))

/-- **the value at the site 0** -/
theorem first (m : Q) (hm : ratO.le ratR.zero m) (N : Nat) (a : Nat → Q) (hp : a (N + 1) = a 0) :
    ratO.le (ratR.mul (dt ratR m (N + 1)) (ratR.mul (a 0) (a 0))) (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (fr ratR m a N)) := by
  have u : ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero) = ratR.one := by lib_ring
  obtain ⟨r, hr'⟩ := RingPos.exist m hm
  have hr : ∀ k, ratR.mul (vv ratR (ratR.add (tw ratR) m) (k + 1)) (r (k + 1)) = ratR.one := fun k => (hr' k).1
  have q := RingDet.ring ratR m r hr a a ratR.one ratR.zero u N (by
    rw [hp]
    generalize a 0 = z
    lib_ring) (by
    rw [hp]
    generalize a 0 = z
    lib_ring)
  have k := RingDet.pivots ratR m r hr ratR.one N
  rw [RingDet.pp_v ratR (ratR.add (tw ratR) m) r hr N] at k
  have n1 := sqs_nn (ratR.add (tw ratR) m) r a (RingPos.pos m hm r (fun k => (hr' k).2)) N
  have vn := (RingPos.vv_up m hm (N + 1)).2
  generalize Pl ratR (ratR.add (tw ratR) m) r ratR.one N = P at q k
  generalize sqs ratR (ratR.add (tw ratR) m) r a N = S1 at q n1
  generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = V at k vn ⊢
  generalize dt ratR m (N + 1) = D at k ⊢
  generalize fr ratR m a N = F at q ⊢
  generalize a 0 = z at q ⊢
  have D1 : D = ratR.mul V P := by
    rw [k]
    unfold tw
    lib_ring
  refine TwistDet.can ratR ratO (ratR.add ratR.one ratR.one) _ _ (of_cert ratR ratO _ _ _ (GaussPos.one_nn ratR ratO) (by lib_ring)) ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ vn (nn_add ratR ratO _ _ n1 n1)) ?_
  have e1 : ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul V F)) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul D (ratR.mul z z)))) =
      ratR.add (ratR.mul V (ratR.add F F)) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul D (ratR.mul z z)))) := by lib_ring
  rw [e1, q, D1]
  lib_ring

/-- **one mode** : w = 4 / v_{N+1}, d = v_{N+1} / dt -/
theorem mode (m : Q) (hm : ratO.le ratR.zero m) (N : Nat) (e : Q) (e0 : ratO.le ratR.zero e) (he : ratR.mul (dt ratR m (N + 1)) e = ratR.one) :
    ∃ (s : Nat → Q) (w d : Q), s 0 = ratR.zero ∧ ratO.le ratR.zero w ∧ ratO.le ratR.zero d ∧ ratR.mul w d = ratR.mul (GaussLoss.fo ratR) e ∧ ∀ a : Nat → Q, a (N + 1) = a 0 →
      ratR.add (a (N + 1)) (ratR.mul (a 0) (s (N + 1))) = ratR.neg (a 0) ∧
      fr ratR m (fun t => ratR.add (a t) (ratR.mul (a 0) (s t))) N = ratR.add (fr ratR m a N) (ratR.mul w (ratR.mul (a 0) (a 0))) ∧
      ratO.le (ratR.mul (a 0) (a 0)) (ratR.mul d (fr ratR m a N)) := by
  obtain ⟨r, hr'⟩ := RingPos.exist m hm
  obtain ⟨hr, r0⟩ := hr' N
  have vn := (RingPos.vv_up m hm (N + 1)).2
  have hs0 : ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) 0) = ratR.zero := by
    show ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) ratR.zero = ratR.zero
    generalize r (N + 1) = y
    lib_ring
  have hs : ∀ t, ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (t + 2)) =
      ratR.add (ratR.mul (ratR.add (tw ratR) m) (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (t + 1))))
        (ratR.neg (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t))) := fun t => by
    show ratR.mul _ (ratR.add (ratR.mul (ratR.add (tw ratR) m) (vv ratR (ratR.add (tw ratR) m) (t + 1))) (ratR.neg (vv ratR (ratR.add (tw ratR) m) t))) = _
    generalize vv ratR (ratR.add (tw ratR) m) (t + 1) = x1
    generalize vv ratR (ratR.add (tw ratR) m) t = x0
    generalize r (N + 1) = y
    generalize tw ratR = z
    lib_ring
  have h2 : ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (N + 1)) = ratR.neg (tw ratR) := by
    have q : ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) (N + 1)) = ratR.neg (ratR.mul (tw ratR) (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (r (N + 1)))) := by
      generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = x1
      generalize r (N + 1) = y
      generalize tw ratR = z
      lib_ring
    rw [q, hr]
    generalize tw ratR = z
    lib_ring
  refine ⟨fun t => ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t), ratR.mul (GaussLoss.fo ratR) (r (N + 1)), ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) e, hs0,
    ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO)) (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO))) r0, ratO.mul_nonneg _ _ vn e0, ?_, fun a hp => ?_⟩
  · have q : ratR.mul (ratR.mul (GaussLoss.fo ratR) (r (N + 1))) (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) e) = ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (r (N + 1))) e) := by
      generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = x1
      generalize r (N + 1) = y
      generalize GaussLoss.fo ratR = z
      lib_ring
    rw [q, hr, ratR.one_mul]
  · obtain ⟨p1, p2⟩ := anti m a (fun t => ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t)) hs0 hs N h2 hp
    refine ⟨p2, p1.trans ?_, ?_⟩
    · show ratR.add _ (ratR.mul (ratR.neg (ratR.mul (tw ratR) (ratR.mul (ratR.neg (ratR.mul (tw ratR) (r (N + 1)))) ratR.one))) (ratR.mul (a 0) (a 0))) = _
      generalize fr ratR m a N = F
      generalize r (N + 1) = y
      generalize a 0 = z
      unfold GaussLoss.fo tw
      lib_ring
    · have f := ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ (first m hm N a hp))
      refine of_cert ratR ratO _ _ _ f ?_
      generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = V
      generalize fr ratR m a N = F
      generalize a 0 = z
      have q : ratR.mul e (ratR.add (ratR.mul V F) (ratR.neg (ratR.mul (dt ratR m (N + 1)) (ratR.mul z z)))) = ratR.add (ratR.mul (ratR.mul V e) F) (ratR.neg (ratR.mul (ratR.mul (dt ratR m (N + 1)) e) (ratR.mul z z))) := by
        generalize dt ratR m (N + 1) = D
        lib_ring
      rw [q, he]
      lib_ring

end RingAnti
#print axioms RingAnti.green
#print axioms RingAnti.anti
#print axioms RingAnti.sqs_nn
#print axioms RingAnti.first
#print axioms RingAnti.mode
