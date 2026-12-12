/-
  ns/CN3DGlobal.lean — T37 goal s6g: every run of the projected Crank–Nicolson Fourier–Galerkin scheme of 3D
  Navier–Stokes from a divergence-free datum stays divergence-free, and its energy never increases, for every
  datum and every truncation, over an ordered ring without zero divisors (no uniqueness of the implicit step).
    div_step3     (1 + hνw)(k · a') = 0 from the step, k · a = 0 and k · F = 0
    div_all3      every a_t is divergence-free
    cn3d_global   Σ|a_t|² ≤ Σ|a_0|² for all t

  Lean 4 core plus ns/CN3DEnergy, ns/PlanarInv (one_add_ne), lib/RingTac. Proofs by hand.
-/
import ns.CN3DEnergy
import ns.PlanarInv

namespace CN3DGlobal
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D GalerkinForce LerayProj LerayProj2 PlanarCN
  DyadicSmallGlobal PlanarInv CN3DEnergy

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem div_step3 (h ν w : R) (k a a' F : V3 R) (st : StepV K h ν w a' a F)
    (ha : dot3 K k a = K.zero) (hF : dot3 K k F = K.zero) :
    K.mul (K.add K.one (K.mul h (K.mul ν w))) (dot3 K k a') = K.zero := by
  have e : K.mul (K.add K.one (K.mul h (K.mul ν w))) (dot3 K k a')
      = K.add (K.add (K.add (K.add
          (K.mul (K.add (K.add a'.x (K.neg a.x))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x)))) k.x)
          (K.mul (K.add (K.add a'.y (K.neg a.y))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y)))) k.y))
          (K.mul (K.add (K.add a'.z (K.neg a.z))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.z a.z)))) F.z)))) k.z))
          (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (dot3 K k a)))
        (K.mul h (dot3 K k F)) := by
    show K.mul (K.add K.one (K.mul h (K.mul ν w))) (K.add (K.add (K.mul k.x a'.x) (K.mul k.y a'.y)) (K.mul k.z a'.z)) = K.add (K.add (K.add (K.add
          (K.mul (K.add (K.add a'.x (K.neg a.x))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x)))) k.x)
          (K.mul (K.add (K.add a'.y (K.neg a.y))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y)))) k.y))
          (K.mul (K.add (K.add a'.z (K.neg a.z))
            (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.z a.z)))) F.z)))) k.z))
          (K.mul (K.add K.one (K.neg (K.mul h (K.mul ν w)))) (K.add (K.add (K.mul k.x a.x) (K.mul k.y a.y)) (K.mul k.z a.z))))
        (K.mul h (K.add (K.add (K.mul k.x F.x) (K.mul k.y F.y)) (K.mul k.z F.z)))
    generalize a'.x = A
    generalize a'.y = B
    generalize a'.z = C
    generalize a.x = x
    generalize a.y = y
    generalize a.z = z
    generalize F.x = fx
    generalize F.y = fy
    generalize F.z = fz
    generalize k.x = kx
    generalize k.y = ky
    generalize k.z = kz
    lib_ring
  rw [e, st.1, st.2.1, st.2.2, ha, hF]
  generalize K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x) = X
  generalize K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y) = Y
  generalize K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.z a.z)))) F.z) = Z
  generalize k.x = kx
  generalize k.y = ky
  generalize k.z = kz
  lib_ring

def sv3 (b b' : I → V3 R) (p : I) : V3 R := add3 K (b' p) (b p)

theorem div_all3 (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) :
    ∀ t r, dot3 K (k r) (a t r) = K.zero
  | 0 => h0
  | t + 1 => fun r =>
    match O.noZD _ _ (div_step3 K h ν (w r) (k r) (a t r) (a (t + 1) r) _ (st t r)
        (div_all3 h10 l δ ι h ν k κ w a hw hh hν hκ h0 st t r) (div_free K (κ r) (k r) _ (hκ r))) with
    | Or.inl e => absurd e (one_add_ne K O h10 _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν (hw r))))
    | Or.inr e => e

def E (l : List I) (b : I → V3 R) : R := lsum K (fun r => dot3 K (b r) (b r)) l

/-- **Global CN energy bound in 3D**: Σ|a_t|² ≤ Σ|a_0|² for every t, every datum, every truncation. -/
theorem cn3d_global (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) :
    ∀ t, Le K O.toCone (E K l (a t)) (E K l (a 0))
  | 0 => le_refl' K O.toCone _
  | t + 1 =>
    have dv := div_all3 K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 st
    have sdiv : ∀ p, dot3 K (add3 K (a (t + 1) p) (a t p)) (k p) = K.zero := fun p => by
      rw [dot3_comm K, dot3_add, dv (t + 1) p, dv t p]
      exact K.zero_add K.zero
    le_trans' K O.toCone _ _ _
      (cn3d_energy K O.toCone l δ ι h ν k κ w (a t) (a (t + 1)) hw hh hν sdiv htri hsym h2 (st t))
      (cn3d_global h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st t)

end Ord
end CN3DGlobal

#print axioms CN3DGlobal.div_step3
#print axioms CN3DGlobal.div_all3
#print axioms CN3DGlobal.cn3d_global
