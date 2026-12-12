/-
  ns/EnstStep.lean — T37 cycle 976 (goal G638, piece c): one step of the enstrophy inequality for the implicit-viscosity
  (backward Euler) Galerkin step (1 + hν w_r) a'_r = a_r + h N_r, over any commutative ring with a nonnegative cone
  (h, ν, w_r ≥ 0; no inverses needed):
    mode_step   ν w|a'|² + h ν² w²|a'|² ≤ ν w|a|² + h|N|²
    enst_step   ν Z' + h ν² A' ≤ ν Z + h Σ_r |N_r|²,   Z = Σ w|a|²,  A = Σ w²|a|².
  Slack: ν w|a' − a|² + h|ν w a' − N|² (from 2a'·a ≤ |a'|² + |a|² and 2νw a'·N ≤ ν²w²|a'|² + |N|²).
  With w_r = |k_r|² and ForceUniform (Σ|N|² ≤ 135ι²·A·Z) the quantity νZ + hν²A is nonincreasing while
  135ι²Z ≤ ν² — next piece.

  Lean 4 core plus ns/ForceBound (lsum_le), ns/FourierGalerkin (V3, dot3), lib/RingTac.
-/
import ns.ForceBound

namespace EnstStep
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- the step relation on one component: (1 + hνw) a' = a + h N -/
def StepC (h ν w a' a n : R) : Prop := K.mul (K.add K.one (K.mul (K.mul h ν) w)) a' = K.add a (K.mul h n)

def Step (h ν w : R) (a' a N : V3 R) : Prop :=
  StepC K h ν w a'.x a.x N.x ∧ StepC K h ν w a'.y a.y N.y ∧ StepC K h ν w a'.z a.z N.z

theorem comp_eq (h ν w a' a n : R) (hs : StepC K h ν w a' a n) :
    a = K.add (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a') (K.neg (K.mul h n)) := by
  rw [hs]; lib_ring

theorem mode_step (h ν w : R) (hh : P.nn h) (hν : P.nn ν) (hw : P.nn w) (a' a N : V3 R) (hs : Step K h ν w a' a N) :
    Le K P (K.add (K.mul (K.mul ν w) (dot3 K a' a')) (K.mul (K.mul h (K.mul (K.mul ν ν) (K.mul w w))) (dot3 K a' a')))
      (K.add (K.mul (K.mul ν w) (dot3 K a a)) (K.mul h (dot3 K N N))) := by
  have hνw : P.nn (K.mul ν w) := P.nn_mul _ _ hν hw
  have sq3 : ∀ v : V3 R, P.nn (dot3 K v v) := fun v => dot3_nn K P v
  let dv : V3 R := ⟨K.add a'.x (K.neg a.x), K.add a'.y (K.neg a.y), K.add a'.z (K.neg a.z)⟩
  let ev : V3 R := ⟨K.add (K.mul (K.mul ν w) a'.x) (K.neg N.x), K.add (K.mul (K.mul ν w) a'.y) (K.neg N.y),
    K.add (K.mul (K.mul ν w) a'.z) (K.neg N.z)⟩
  refine ⟨K.add (K.mul (K.mul ν w) (dot3 K dv dv)) (K.mul h (dot3 K ev ev)),
    P.nn_add _ _ (P.nn_mul _ _ hνw (sq3 dv)) (P.nn_mul _ _ hh (sq3 ev)), ?_⟩
  have ex := comp_eq K h ν w a'.x a.x N.x hs.1
  have ey := comp_eq K h ν w a'.y a.y N.y hs.2.1
  have ez := comp_eq K h ν w a'.z a.z N.z hs.2.2
  show K.add (K.add (K.mul (K.mul ν w) (dot3 K a' a')) (K.mul (K.mul h (K.mul (K.mul ν ν) (K.mul w w))) (dot3 K a' a')))
      (K.add (K.mul (K.mul ν w) (dot3 K dv dv)) (K.mul h (dot3 K ev ev)))
    = K.add (K.mul (K.mul ν w) (dot3 K a a)) (K.mul h (dot3 K N N))
  unfold dot3
  show K.add (K.add (K.mul (K.mul ν w) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))
      (K.mul (K.mul h (K.mul (K.mul ν ν) (K.mul w w))) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))))
      (K.add (K.mul (K.mul ν w) (K.add (K.add (K.mul (K.add a'.x (K.neg a.x)) (K.add a'.x (K.neg a.x)))
          (K.mul (K.add a'.y (K.neg a.y)) (K.add a'.y (K.neg a.y)))) (K.mul (K.add a'.z (K.neg a.z)) (K.add a'.z (K.neg a.z)))))
        (K.mul h (K.add (K.add (K.mul (K.add (K.mul (K.mul ν w) a'.x) (K.neg N.x)) (K.add (K.mul (K.mul ν w) a'.x) (K.neg N.x)))
          (K.mul (K.add (K.mul (K.mul ν w) a'.y) (K.neg N.y)) (K.add (K.mul (K.mul ν w) a'.y) (K.neg N.y))))
          (K.mul (K.add (K.mul (K.mul ν w) a'.z) (K.neg N.z)) (K.add (K.mul (K.mul ν w) a'.z) (K.neg N.z))))))
    = K.add (K.mul (K.mul ν w) (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z)))
      (K.mul h (K.add (K.add (K.mul N.x N.x) (K.mul N.y N.y)) (K.mul N.z N.z)))
  rw [ex, ey, ez]
  lib_ring

theorem enst_step (l : List I) (h ν : R) (hh : P.nn h) (hν : P.nn ν) (w : I → R) (hw : ∀ r, P.nn (w r))
    (a' a N : I → V3 R) (hs : ∀ r, Step K h ν (w r) (a' r) (a r) (N r)) :
    Le K P (K.add (K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l)))
      (K.add (K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => dot3 K (N r) (N r)) l))) := by
  have t := lsum_le K P _ _ (fun r => mode_step K P h ν (w r) hh hν (hw r) (a' r) (a r) (N r) (hs r)) l
  rw [lsum_add, lsum_add] at t
  have e1 : lsum K (fun r => K.mul (K.mul ν (w r)) (dot3 K (a' r) (a' r))) l
      = K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e2 : lsum K (fun r => K.mul (K.mul h (K.mul (K.mul ν ν) (K.mul (w r) (w r)))) (dot3 K (a' r) (a' r))) l
      = K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e3 : lsum K (fun r => K.mul (K.mul ν (w r)) (dot3 K (a r) (a r))) l
      = K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e4 : lsum K (fun r => K.mul h (dot3 K (N r) (N r))) l = K.mul h (lsum K (fun r => dot3 K (N r) (N r)) l) :=
    lsum_mul_left K h _ l
  rw [e1, e2, e3, e4] at t
  exact t

end Gen

end EnstStep

#print axioms EnstStep.mode_step
#print axioms EnstStep.enst_step
