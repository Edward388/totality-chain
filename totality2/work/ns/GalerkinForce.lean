/-
  ns/GalerkinForce.lean — T37 cycle 887 (goal G574b): the truncated nonlinearity as a vector field on the modes.
  Over any commutative ring, with c(p,q,r) = δ(p,q,r)·ι(u_p·k_q) and
    Nl_r = Σ_{p∈l} Σ_{q∈l} c(p,q,r) v_q        (a vector in R³ for every mode r),
  the trilinear form of FourierGalerkin is B(u, v, w) = Σ_{r∈l} w_r · Nl_r. Hence (neutral_force) for a
  divergence-free u and symmetric triads, Σ_r u_r · Nl_r(u, u) = 0 in characteristic ≠ 2: the forcing −Nl of the
  semi-implicit Galerkin step is energy-neutral, and stays so after the Leray projection (LerayProj2.proj_test).

  Lean 4 core plus ns/FourierGalerkin (B, antisym/neutral, lsum_swap), NSChain (lsum lemmas), lib/RingTac.
-/
import ns.FourierGalerkin
import ns.LerayProj2
import lib.RingTac

namespace GalerkinForce
open DetChain NSChain LibRing FourierGalerkin LerayProj LerayProj2

section Gen
variable {R : Type} (K : CRing R) {I : Type}

def coef (δ : I → I → I → R) (ι : R) (k u : I → V3 R) (p q r : I) : R :=
  K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))

/-- The nonlinear force at mode r. -/
def Nl (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I) : V3 R :=
  ⟨lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l,
   lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l,
   lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l⟩

theorem dot_force (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (w : V3 R) (r : I) :
    dot3 K w (Nl K l δ ι k u v r)
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (dot3 K (v q) w)) l) l := by
  show K.add (K.add (K.mul w.x (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l))
      (K.mul w.y (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l)))
      (K.mul w.z (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l)) = _
  rw [← lsum_mul_left K w.x, ← lsum_mul_left K w.y, ← lsum_mul_left K w.z, ← lsum_add, ← lsum_add]
  apply lsum_ext
  intro p
  rw [← lsum_mul_left K w.x, ← lsum_mul_left K w.y, ← lsum_mul_left K w.z, ← lsum_add, ← lsum_add]
  apply lsum_ext
  intro q
  show K.add (K.add (K.mul w.x (K.mul (coef K δ ι k u p q r) (v q).x)) (K.mul w.y (K.mul (coef K δ ι k u p q r) (v q).y)))
      (K.mul w.z (K.mul (coef K δ ι k u p q r) (v q).z))
    = K.mul (coef K δ ι k u p q r) (K.add (K.add (K.mul (v q).x w.x) (K.mul (v q).y w.y)) (K.mul (v q).z w.z))
  generalize coef K δ ι k u p q r = c
  lib_ring

/-- B(u, v, w) = Σ_r w_r · Nl_r. -/
theorem B_eq (l : List I) (δ : I → I → I → R) (ι : R) (k u v w : I → V3 R) :
    B K l δ ι k u v w = lsum K (fun r => dot3 K (w r) (Nl K l δ ι k u v r)) l := by
  rw [lsum_ext K _ _ (fun r => dot_force K l δ ι k u v (w r) r) l]
  unfold B
  -- Σ_p Σ_q Σ_r X  →  Σ_p Σ_r Σ_q X  →  Σ_r Σ_p Σ_q X
  rw [lsum_ext K _ (fun p => lsum K (fun r => lsum K (fun q =>
      K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (dot3 K (v q) (w r))) l) l)
    (fun p => lsum_swap K (fun q r => K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (dot3 K (v q) (w r))) l l) l]
  rw [lsum_swap K (fun p r => lsum K (fun q =>
      K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (dot3 K (v q) (w r))) l) l l]
  rfl

/-- **Neutral force**: Σ_r u_r · Nl_r(u, u) = 0 for divergence-free u, triads, char ≠ 2. -/
theorem neutral_force (l : List I) (δ : I → I → I → R) (ι : R) (k u : I → V3 R)
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero) :
    lsum K (fun r => dot3 K (u r) (Nl K l δ ι k u u r)) l = K.zero := by
  rw [← B_eq]; exact neutral K l δ ι k u u hdiv htri hsym h2

/-- **Projected neutral force**: with the Leray projection on every mode, Σ_r u_r · P_r(Nl_r(u, u)) = 0. -/
theorem proj_neutral (l : List I) (δ : I → I → I → R) (ι : R) (k u : I → V3 R) (κ : I → R)
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero) :
    lsum K (fun r => dot3 K (u r) (proj K (κ r) (k r) (Nl K l δ ι k u u r))) l = K.zero := by
  rw [lsum_ext K _ (fun r => dot3 K (u r) (Nl K l δ ι k u u r)) (fun r => by
    rw [proj_test K (κ r) (k r) (u r) _ (by rw [dot3_comm K]; exact hdiv r)]) l]
  exact neutral_force K l δ ι k u hdiv htri hsym h2

end Gen

end GalerkinForce

#print axioms GalerkinForce.dot_force
#print axioms GalerkinForce.B_eq
#print axioms GalerkinForce.neutral_force
#print axioms GalerkinForce.proj_neutral
