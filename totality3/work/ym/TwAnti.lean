/-
  ym/TwAnti — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 27): the coupling of the gauge field to the change of
  the background, and what it gives when the gauge field is completed.
  When the holonomies change between the two times, the time plaquettes have a neutral part of first order, and the second order of the action has besides
  |y − d k|² a term linear in this change and bilinear in k and the fields.  Its part in k is written here as −2 λ Re(q k̄), q = Σ d̄ y.
    cmpl     **|y − d k|² − 2 λ Re(q k̄) + (1 + λ)² w |q|² = |y|² + m |(1 + λ) w q − k|²**, w the inverse of m
    anti     for t transverse for d, u for d + e and λ = 1: the step is **|t − u|² − 4 w |Σ ē u|²** after the shift of k, four times the term of ym/TwTurn
    drop     so it lies below the step without the coupling by 3 w |Σ ē u|²
  The value λ = 1 for the plaquettes of SU(2) comes from an expansion by hand (checked in double precision, tools/ym_antiscreen.py) and is not proved here;
  it holds up to terms with t − u in place of u and terms of higher order in the phases.  With λ = 1 the term lowers the action of a moving background; a
  count by hand gives with it the sign for which the coupling decreases with the scale.  That sign is not proved here either.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwTurn

namespace TwAnti

open YMChain QBinom UVRec GaussLoss GaussSum
open TwMode (Cx cm ca cn cc cq re cxe dv ma)
open TwFour (rs)
open TwCurl (mo)
open TwSlice (md)
open TwTurn (df fib dv_u)
open TwDrift (cq_nn)

variable {R : Type} (K : DetChain.CRing R)

theorem ex (r : R) (q k : Cx R) : cq K (ca K (rs K r q) (cm K (mo K) k)) = K.add (K.add (K.mul (K.mul r r) (cq K q)) (cq K k)) (K.neg (K.mul r (K.add (re K q k) (re K q k)))) := by
  cases q
  cases k
  dsimp only [cq, ca, rs, cm, mo, re]
  lib_ring

/-- a completed square with the factor μ -/
theorem sqw (m w μ : R) (hw : K.mul m w = K.one) (q k : Cx R) : K.mul m (cq K (ca K (rs K (K.mul μ w) q) (cm K (mo K) k))) =
    K.add (K.add (K.mul (K.mul μ μ) (K.mul w (cq K q))) (K.mul m (cq K k))) (K.neg (K.mul μ (K.add (re K q k) (re K q k)))) := by
  rw [ex]
  generalize cq K q = x
  generalize cq K k = y
  generalize re K q k = z
  have e : K.mul m (K.add (K.add (K.mul (K.mul (K.mul μ w) (K.mul μ w)) x) y) (K.neg (K.mul (K.mul μ w) (K.add z z)))) =
      K.add (K.add (K.mul (K.mul m w) (K.mul (K.mul μ μ) (K.mul w x))) (K.mul m y)) (K.neg (K.mul (K.mul m w) (K.mul μ (K.add z z)))) := by lib_ring
  rw [e, hw]
  lib_ring

section
variable (d1 d2 d3 : Cx R) (w : R) (hw : K.mul (ma K d1 d2 d3) w = K.one)

/-- |y − d k|² -/
def st (y1 y2 y3 k : Cx R) : R := ma K (ca K y1 (cm K (mo K) (cm K d1 k))) (ca K y2 (cm K (mo K) (cm K d2 k))) (ca K y3 (cm K (mo K) (cm K d3 k)))

include hw in
/-- **the completed square with the coupling λ** -/
theorem cmpl (y1 y2 y3 k : Cx R) (l : R) :
    K.add (K.add (st K d1 d2 d3 y1 y2 y3 k) (K.neg (K.mul l (K.add (re K (dv K d1 d2 d3 y1 y2 y3) k) (re K (dv K d1 d2 d3 y1 y2 y3) k)))))
      (K.mul (K.mul (K.add K.one l) (K.add K.one l)) (K.mul w (cq K (dv K d1 d2 d3 y1 y2 y3)))) =
    K.add (ma K y1 y2 y3) (K.mul (ma K d1 d2 d3) (cq K (ca K (rs K (K.mul (K.add K.one l) w) (dv K d1 d2 d3 y1 y2 y3)) (cm K (mo K) k)))) := by
  have p := fib K d1 d2 d3 w hw y1 y2 y3 k
  have o : w = K.mul K.one w := by lib_ring
  have a := sqw K _ w K.one hw (dv K d1 d2 d3 y1 y2 y3) k
  rw [← o] at a
  rw [a] at p
  rw [sqw K _ w _ hw]
  revert p
  show K.add (st K d1 d2 d3 y1 y2 y3 k) _ = _ → _
  generalize st K d1 d2 d3 y1 y2 y3 k = s
  generalize K.mul w (cq K (dv K d1 d2 d3 y1 y2 y3)) = x
  generalize K.mul (ma K d1 d2 d3) (cq K k) = v
  generalize re K (dv K d1 d2 d3 y1 y2 y3) k = z
  generalize ma K y1 y2 y3 = y
  intro p
  have e : K.add (K.add s (K.neg (K.mul l (K.add z z)))) (K.mul (K.mul (K.add K.one l) (K.add K.one l)) x) =
      K.add (K.add s x) (K.add (K.neg (K.mul l (K.add z z))) (K.mul (K.add (K.add l l) (K.mul l l)) x)) := by lib_ring
  rw [e, p]
  lib_ring

variable (e1 e2 e3 t1 t2 t3 u1 u2 u3 : Cx R) (ht : dv K d1 d2 d3 t1 t2 t3 = ⟨K.zero, K.zero⟩)
  (hu : dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) u1 u2 u3 = ⟨K.zero, K.zero⟩)

/-- the step with the doubled coupling -/
def s2 (k : Cx R) : R := K.add (st K d1 d2 d3 (df K t1 u1) (df K t2 u2) (df K t3 u3) k)
  (K.neg (K.mul K.one (K.add (re K (dv K e1 e2 e3 u1 u2 u3) k) (re K (dv K e1 e2 e3 u1 u2 u3) k))))

include hw ht hu in
/-- **the step of a moving background with the coupling λ = 1** -/
theorem anti (k : Cx R) : K.add (s2 K d1 d2 d3 e1 e2 e3 t1 t2 t3 u1 u2 u3 k) (K.mul (fo K) (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3)))) =
    K.add (ma K (df K t1 u1) (df K t2 u2) (df K t3 u3)) (K.mul (ma K d1 d2 d3) (cq K (ca K (rs K (K.mul (K.add K.one K.one) w) (dv K e1 e2 e3 u1 u2 u3)) (cm K (mo K) k)))) := by
  have p := cmpl K d1 d2 d3 w hw (df K t1 u1) (df K t2 u2) (df K t3 u3) k K.one
  rw [dv_u K d1 d2 d3 e1 e2 e3 t1 t2 t3 u1 u2 u3 ht hu] at p
  have f : fo K = K.mul (K.add K.one K.one) (K.add K.one K.one) := by
    unfold fo tw
    lib_ring
  rw [f]
  exact p

variable (O : ORing K) (h1 : O.le K.zero K.one) (w0 : O.le K.zero w)

include h1 w0 in
/-- **the coupling lowers the step**: the two values at the completed gauge field -/
theorem drop (x : R) : O.le (K.add (K.add x (K.neg (K.mul (fo K) (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3))))))
      (K.mul (K.add K.one (K.add K.one K.one)) (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3))))) (K.add x (K.neg (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3))))) ∧
    O.le (K.add x (K.neg (K.mul (fo K) (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3)))))) (K.add x (K.neg (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3))))) := by
  have z := O.mul_nonneg _ _ w0 (cq_nn K O (dv K e1 e2 e3 u1 u2 u3))
  revert z
  generalize K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3)) = y
  intro z
  refine ⟨R2aAbs.leq K O _ _ ?_, of_cert K O _ _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)) z) ?_⟩
  · unfold fo tw
    lib_ring
  · unfold fo tw
    lib_ring
end

end TwAnti
#print axioms TwAnti.ex
#print axioms TwAnti.sqw
#print axioms TwAnti.cmpl
#print axioms TwAnti.anti
#print axioms TwAnti.drop
