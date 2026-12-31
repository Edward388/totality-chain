/-
  ns/CNYoungV.lean — T37 goal G795cnR3-L-7d-2a (the Crank-Nicolson form of the higher event chain, step piece):
  the Young form ns/CNYoung.cn_young of the exact CN enstrophy identity, with an extra weight V >= 0 on every mode,
  over any commutative ring with a nonnegative cone. For a' - a = h(-nu w (a' + a) + F) on every mode (PlanarCN.StepV)
  and s = a' + a:
      2nu sum wV|a'|^2 + h nu^2 sum w^2 V|s|^2 <= 2nu sum wV|a|^2 + h sum V|F|^2.
  This is the CN analogue of ns/EnstStepV.enst_stepV (the backward-Euler step behind the event chain
  ns/EventH2 .. ns/EventH5): the dissipation sits on the midpoint sum s, and F is the nonlinear term at the midpoint.
    mode_v      the one-mode inequality times V (CNYoung.cn_young on a one-element list)
    cn_young_v  the summed statement
  Lean 4 core plus ns/CNYoung. Proofs by hand.
-/
import ns.CNYoung

namespace CNYoungV
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN CNYoung

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- **One mode, weighted by V.** -/
theorem mode_v (h ν w V : R) (hh : P.nn h) (hV : P.nn V) (a a' F : V3 R) (st : StepV K h ν w a' a F) :
    Le K P (K.mul V (K.add (K.mul (K.add ν ν) (K.mul w (dot3 K a' a')))
        (K.mul (K.mul h (K.mul ν ν)) (K.mul w (K.mul w (dot3 K (add3 K a' a) (add3 K a' a)))))))
      (K.mul V (K.add (K.mul (K.add ν ν) (K.mul w (dot3 K a a))) (K.mul h (dot3 K F F)))) := by
  have c := cn_young K P (fun _ : Unit => w) h ν hh (fun _ => a) (fun _ => a') (fun _ => F) (fun _ => st) [()]
  match c with
  | ⟨d, hd, ed⟩ =>
    refine ⟨K.mul V d, P.nn_mul _ _ hV hd, ?_⟩
    have ed' : K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul w (dot3 K a' a')) K.zero))
        (K.mul (K.mul h (K.mul ν ν)) (K.add (K.mul w (K.mul w (dot3 K (add3 K a' a) (add3 K a' a)))) K.zero))) d
        = K.add (K.mul (K.add ν ν) (K.add (K.mul w (dot3 K a a)) K.zero)) (K.mul h (K.add (dot3 K F F) K.zero)) := ed
    calc K.add (K.mul V (K.add (K.mul (K.add ν ν) (K.mul w (dot3 K a' a')))
          (K.mul (K.mul h (K.mul ν ν)) (K.mul w (K.mul w (dot3 K (add3 K a' a) (add3 K a' a))))))) (K.mul V d)
        = K.mul V (K.add (K.add (K.mul (K.add ν ν) (K.add (K.mul w (dot3 K a' a')) K.zero))
          (K.mul (K.mul h (K.mul ν ν)) (K.add (K.mul w (K.mul w (dot3 K (add3 K a' a) (add3 K a' a)))) K.zero))) d) := by
          lib_ring
      _ = K.mul V (K.add (K.mul (K.add ν ν) (K.add (K.mul w (dot3 K a a)) K.zero)) (K.mul h (K.add (dot3 K F F) K.zero))) := by
          rw [ed']
      _ = K.mul V (K.add (K.mul (K.add ν ν) (K.mul w (dot3 K a a))) (K.mul h (dot3 K F F))) := by lib_ring

/-- **CN enstrophy, Young form, with an extra weight V.** -/
theorem cn_young_v (w V : I → R) (hV : ∀ r, P.nn (V r)) (h ν : R) (hh : P.nn h) (a a' F : I → V3 R)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r)) (l : List I) :
    Le K P (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (K.mul (w r) (w r)) (V r))
          (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) l)))
      (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => K.mul (V r) (dot3 K (F r) (F r))) l))) := by
  have t := lsum_le2 K P _ _ (fun r => mode_v K P h ν (w r) (V r) hh (hV r) (a r) (a' r) (F r) (st r)) l
  have eL : lsum K (fun r => K.mul (V r) (K.add (K.mul (K.add ν ν) (K.mul (w r) (dot3 K (a' r) (a' r))))
      (K.mul (K.mul h (K.mul ν ν)) (K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))))))) l
      = K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (K.mul (w r) (w r)) (V r))
          (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) l)) := by
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have eR : lsum K (fun r => K.mul (V r) (K.add (K.mul (K.add ν ν) (K.mul (w r) (dot3 K (a r) (a r))))
      (K.mul h (dot3 K (F r) (F r))))) l
      = K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => K.mul (V r) (dot3 K (F r) (F r))) l)) := by
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [eL, eR] at t
  exact t

end Gen
end CNYoungV

#print axioms CNYoungV.mode_v
#print axioms CNYoungV.cn_young_v
