/-
  ym/TwMode2 — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 45): the two polarisations of one mode put
  together, in the form of ym/TwGrow.
    stp      the moving barrier of ym/TwNet for a diagonal lowered by any ℓ_n and links with squares ≥ 1 − λ_n, λ_n ≥ 0:
             **x_{n+1} = h_n² x_n + (h_{n+1} − h_n) − ℓ_n + λ_n gives C_{n+1} ≤ (G_n + x_n) C_n**; so ym/TwEnds.chain applies with 3 δ = ℓ − λ
    del      for a polarisation f with ℓ = 4 w (f·e)² and λ = μ (f·e)²: 3 δ = (4 w − μ)(f·e)²
    pols     **the sum over the two polarisations is (4 w − μ)(e·e − (e·n)²)**
    mode     with U² |a|² = 1, a gain J (|e|² − U² (a·e)²), J ≥ α U³, and a cost at most β U⁵ (a·e)² + r:
             **cost − gain ≤ −U⁵ nt + r**, nt = α (|a|² |e|² − (a·e)²) − β (a·e)² of ym/TwAng
  For small phases one expects J ≈ 3 U³ and β ≈ 8/3 from ym/TwLead and ym/TwPhas, for twice the logarithm of the determinant.  That J and the cost have these sizes with
  errors which can be summed over the modes is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwTwo

namespace TwMode2

open YMChain QBinom UVRec GaussLoss
open TwPiv (C C_s)
open TwistDet (can)
open TwAng (ip sq3 nt)
open TwFrame (dot)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable (p b G h x l y : Nat → R) (gh : ∀ n, K.mul (G n) (h n) = K.one) (hp : ∀ n, O.le (p (n + 1)) (K.add (K.add (G (n + 1)) (h (n + 1))) (K.neg (l n))))
  (hb : ∀ n, O.le (K.add K.one (K.neg (y n))) (b n)) (hb0 : ∀ n, O.le K.zero (b n)) (y0 : ∀ n, O.le K.zero (y n))
  (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.add (l n) (K.neg (y n))))))
  (r1 : ∀ n, O.le K.one (K.add (G n) (x n)))

include gh hp hb hb0 y0 hx r1 in
/-- **the moving barrier for any lowering** -/
theorem stp (h1 : O.le K.zero K.one) (C0 : ∀ n, O.le K.zero (C K p b n)) (h0 : O.le (p 0) (K.add (G 0) (x 0))) : ∀ n, O.le (C K p b (n + 1)) (K.mul (K.add (G n) (x n)) (C K p b n))
  | 0 => by
    show O.le (p 0) (K.mul (K.add (G 0) (x 0)) K.one)
    refine O.le_trans _ _ _ h0 (R2aAbs.leq K O _ _ ?_)
    generalize K.add (G 0) (x 0) = z
    lib_ring
  | n + 1 => by
    have q := stp h1 C0 h0 n
    have ρ0 := O.le_trans _ _ _ h1 (r1 n)
    refine can K O (K.add (G n) (x n)) _ _ (r1 n) ?_
    have a1 := O.mul_nonneg _ _ (hb0 n) (to_sub K O _ _ q)
    have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ρ0 (to_sub K O _ _ (hp n))) (C0 (n + 1))
    have a3 := O.mul_nonneg _ _ (to_sub K O _ _ (hb n)) (C0 (n + 1))
    have a4 := O.mul_nonneg _ _ (TwistGap.sq0 K O (K.mul (h n) (x n))) (C0 (n + 1))
    have a5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (y0 n) (to_sub K O _ _ (r1 n))) (C0 (n + 1))
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a1 a2) (nn_add K O _ _ (nn_add K O _ _ a3 a4) a5)) ?_
    rw [C_s, hx]
    have g := gh n
    revert g
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize p (n + 1) = p'
    generalize b n = b'
    generalize l n = e
    generalize y n = k
    generalize G (n + 1) = a'
    generalize h (n + 1) = z'
    generalize G n = a
    generalize h n = z
    generalize x n = v
    intro g
    have g' : K.add (K.mul (K.mul a z) (K.add (K.mul z v) (K.neg K.one))) K.one = K.mul z v := by
      rw [g]
      lib_ring
    have e1 : K.add (K.mul (K.add a v) (K.mul (K.add a' (K.add (K.mul (K.mul z z) v) (K.add (K.add z' (K.neg z)) (K.neg (K.add e (K.neg k)))))) c'))
          (K.neg (K.mul (K.add a v) (K.add (K.mul p' c') (K.neg (K.mul b' c))))) =
        K.add (K.add (K.add (K.mul b' (K.add (K.mul (K.add a v) c) (K.neg c'))) (K.mul (K.mul (K.add a v) (K.add (K.add (K.add a' z') (K.neg e)) (K.neg p'))) c'))
          (K.add (K.add (K.mul (K.add b' (K.neg (K.add K.one (K.neg k)))) c') (K.mul (K.mul (K.mul z v) (K.mul z v)) c')) (K.mul (K.mul k (K.add (K.add a v) (K.neg K.one))) c')))
          (K.mul (K.add (K.add (K.mul (K.mul a z) (K.add (K.mul z v) (K.neg K.one))) K.one) (K.neg (K.mul z v))) c') := by lib_ring
    rw [e1, g']
    lib_ring
end

/-- the lowering of one polarisation -/
theorem del (w μ T s : R) (hT : K.mul (K.add K.one (tw K)) T = K.one) :
    K.mul (K.add K.one (tw K)) (K.mul T (K.mul (K.add (K.mul (fo K) w) (K.neg μ)) s)) = K.add (K.mul (K.mul (fo K) w) s) (K.neg (K.mul μ s)) := by
  have e : K.mul (K.add K.one (tw K)) (K.mul T (K.mul (K.add (K.mul (fo K) w) (K.neg μ)) s)) = K.mul (K.mul (K.add K.one (tw K)) T) (K.mul (K.add (K.mul (fo K) w) (K.neg μ)) s) := by
    generalize K.add K.one (tw K) = c
    generalize K.mul (K.add (K.mul (fo K) w) (K.neg μ)) s = d
    lib_ring
  rw [e, hT]
  generalize fo K = f
  lib_ring

/-- **the gain of the two polarisations** -/
theorem pols (n f1 f2 e : R × R × R) (c : R) (h : ∀ x, K.add (K.add (K.mul (dot K x f1) (dot K x f1)) (K.mul (dot K x f2) (dot K x f2))) (K.mul (dot K x n) (dot K x n)) = dot K x x) :
    K.add (K.mul c (K.mul (dot K e f1) (dot K e f1))) (K.mul c (K.mul (dot K e f2) (dot K e f2))) = K.mul c (K.add (dot K e e) (K.neg (K.mul (dot K e n) (dot K e n)))) := by
  rw [← TwFrame.trace K n f1 f2 h e]
  lib_ring

/-- **one mode in the form of the sum over the modes** -/
theorem mode (e1 e2 e3 a1 a2 a3 α β U J cst r : R) (hU : K.mul (K.mul U U) (sq3 K a1 a2 a3) = K.one)
    (hJ : O.le (K.mul α (K.mul U (K.mul U U))) J) (hc : O.le cst (K.add (K.mul β (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (ip K e1 e2 e3 a1 a2 a3))) r)) :
    O.le (K.add cst (K.neg (K.mul J (K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3)))))))
      (K.add (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (nt K e1 e2 e3 α β a1 a2 a3))) r) := by
  have q : O.le K.zero (K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3)))) := by
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O U) (TwOrb.cs K O e1 e2 e3 a1 a2 a3)) (R2aAbs.leq K O _ _ ?_)
    have e : ∀ m E p : R, K.mul (K.mul U U) (K.add (K.mul m E) (K.neg p)) = K.add (K.mul (K.mul (K.mul U U) m) E) (K.neg (K.mul (K.mul U U) p)) := fun m E p => by lib_ring
    rw [e, hU]
    generalize sq3 K e1 e2 e3 = E
    generalize ip K e1 e2 e3 a1 a2 a3 = p
    lib_ring
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ q (to_sub K O _ _ hJ)) (to_sub K O _ _ hc)) ?_
  unfold nt
  revert hU
  generalize sq3 K a1 a2 a3 = m
  generalize sq3 K e1 e2 e3 = E
  generalize ip K e1 e2 e3 a1 a2 a3 = p
  intro hU
  have f : K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (K.add (K.mul α (K.add (K.mul m E) (K.neg p))) (K.neg (K.mul β p))) =
      K.add (K.mul (K.mul (K.mul U U) m) (K.mul (K.mul α (K.mul U (K.mul U U))) E)) (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (K.mul (K.add α β) p))) := by lib_ring
  rw [f, hU]
  lib_ring

end TwMode2
#print axioms TwMode2.stp
#print axioms TwMode2.del
#print axioms TwMode2.pols
#print axioms TwMode2.mode
