/-
  ns/Tri4.lean — T37 cycle 1089 (goal G717 preparation): the fourth-power triad inequality. For integer triads
  k_p + k_q + k_r = 0 (cast into an ordered field):
    tri4          |k_r|⁴ ≤ 8(|k_p|⁴ + |k_q|⁴)      (square tri_sq and (a+b)² ≤ 2a² + 2b²)
    delta_tri4    δ·W_r ≤ δ·8(W_p + W_q)  for W = |k|⁴ — the hypothesis of ForceSobW.total_sobWc with c = 8.

  Lean 4 core plus ns/CastZAdd (tri_sq), ns/EnstLocal (sq_mono).
-/
import ns.CastZAdd
import ns.EnstLocal

namespace Tri4
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin NormCompare CubeCount CastZAdd

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def k8 : R := K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))

theorem tri4 (kp kq kr : Mode) (h : TriadSparse.tadd (TriadSparse.tadd kp kq) kr = TriadSparse.zero3) :
    Le K O.toCone (K.mul (dot3 K (kvec K kr) (kvec K kr)) (dot3 K (kvec K kr) (kvec K kr)))
      (K.mul (k8 K) (K.add (K.mul (dot3 K (kvec K kp) (kvec K kp)) (dot3 K (kvec K kp) (kvec K kp)))
        (K.mul (dot3 K (kvec K kq) (kvec K kq)) (dot3 K (kvec K kq) (kvec K kq))))) := by
  have t := tri_sq K O.toCone kp kq kr h
  have nr : O.nn (dot3 K (kvec K kr) (kvec K kr)) := ForceBound.dot3_nn K O.toCone _
  generalize dot3 K (kvec K kp) (kvec K kp) = a at t ⊢
  generalize dot3 K (kvec K kq) (kvec K kq) = b at t ⊢
  generalize dot3 K (kvec K kr) (kvec K kr) = c at t nr ⊢
  have hs : O.nn (K.add (K.add a a) (K.add b b)) := by
    cases t with
    | intro d hd => rw [← hd.2]; exact O.nn_add _ _ nr hd.1
  have sq := EnstLocal.sq_mono K O _ _ nr hs t
  refine le_trans' K O.toCone _ _ _ sq ⟨K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))),
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))) (O.nn_sq _), ?_⟩
  unfold k8; lib_ring

theorem delta_tri4 {I : Type} (kz : I → Mode) (p q r : I) :
    Le K O.toCone (K.mul (TriadSparse.delta K kz p q r)
        (K.mul (dot3 K (kvec K (kz r)) (kvec K (kz r))) (dot3 K (kvec K (kz r)) (kvec K (kz r)))))
      (K.mul (TriadSparse.delta K kz p q r) (K.mul (k8 K)
        (K.add (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (kvec K (kz p)) (kvec K (kz p))))
          (K.mul (dot3 K (kvec K (kz q)) (kvec K (kz q))) (dot3 K (kvec K (kz q)) (kvec K (kz q))))))) := by
  show Le K O.toCone (K.mul (cond (decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3)) K.one K.zero) _)
    (K.mul (cond (decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3)) K.one K.zero) _)
  cases hd : decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3) with
  | false => exact ⟨K.zero, O.nn_zero, by show K.add (K.mul K.zero _) K.zero = K.mul K.zero _; lib_ring⟩
  | true => exact le_mul_nn K O.toCone K.one _ _ (RatModel.nn_one' K O.toCone) (tri4 K O (kz p) (kz q) (kz r) (of_decide_eq_true hd))

end Gen

end Tri4

#print axioms Tri4.tri4
#print axioms Tri4.delta_tri4
