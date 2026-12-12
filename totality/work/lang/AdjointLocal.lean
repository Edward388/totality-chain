/-
  lang/AdjointLocal — T43, cycle 142 (functoriality, local, unramified): the adjoint lift Ad : GL2 → GL3 (Gelbart–Jacquet).

  Ad π = Sym² π ⊗ det⁻¹ has Satake data (α/β, 1, β/α) = e·(α², αβ, β²) with e = (αβ)⁻¹. With t = α + β, d = αβ, e d = 1:
      Π(1 − λX) = 1 − (t²e − 1)X + (t²e − 1)X² − X³ = (1 − X)(1 − (t²e − 2)X + X²),
  a function of (t, e) only:
    ad_poly      cf [eα², eαβ, eβ²] = 1, −(t²e − 1), t²e − 1, −1, 0, …          (Sym2Local.sym2_poly + SymNLocal.cf_scale)

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Sym2Local
import lang.SymNLocal
import lib.RingTac

namespace AdjointLocal

open GLnLocal SymNLocal

variable {R : Type} (K : DetChain.CRing R)

def cAd (t e : R) : Nat → R
  | 0 => K.one
  | 1 => K.neg (K.add (K.mul (K.mul t t) e) (K.neg K.one))
  | 2 => K.add (K.mul (K.mul t t) e) (K.neg K.one)
  | 3 => K.neg K.one
  | _ + 4 => K.zero

/-- **The adjoint Satake polynomial depends only on (t, d⁻¹).** -/
theorem ad_poly (α β e : R) (he : K.mul e (K.mul α β) = K.one) : ∀ k,
    cf K ([K.mul α α, K.mul α β, K.mul β β].map (K.mul e)) k = cAd K (K.add α β) e k
  | 0 => rfl
  | 1 => by
    rw [cf_scale, Sym2Local.sym2_poly]
    show K.mul (K.mul K.one e) (K.neg (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β)))) = _
    rw [show K.mul (K.mul K.one e) (K.neg (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β))))
        = K.neg (K.add (K.mul (K.mul (K.add α β) (K.add α β)) e) (K.neg (K.mul e (K.mul α β)))) by lib_ring, he]
    rfl
  | 2 => by
    rw [cf_scale, Sym2Local.sym2_poly]
    show K.mul (K.mul (K.mul K.one e) e) (K.mul (K.mul α β) (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β)))) = _
    rw [show K.mul (K.mul (K.mul K.one e) e) (K.mul (K.mul α β) (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.mul α β))))
        = K.mul (K.mul e (K.mul α β)) (K.add (K.mul (K.mul (K.add α β) (K.add α β)) e) (K.neg (K.mul e (K.mul α β)))) by lib_ring, he]
    show _ = K.add (K.mul (K.mul (K.add α β) (K.add α β)) e) (K.neg K.one)
    lib_ring
  | 3 => by
    rw [cf_scale, Sym2Local.sym2_poly]
    show K.mul (K.mul (K.mul (K.mul K.one e) e) e) (K.neg (K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β))) = _
    rw [show K.mul (K.mul (K.mul (K.mul K.one e) e) e) (K.neg (K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul α β)))
        = K.neg (K.mul (K.mul (K.mul e (K.mul α β)) (K.mul e (K.mul α β))) (K.mul e (K.mul α β))) by lib_ring, he]
    show _ = K.neg K.one; lib_ring
  | k + 4 => by
    rw [cf_scale, Sym2Local.sym2_poly]
    show K.mul _ K.zero = K.zero
    exact DetChain.mul_zero K _

end AdjointLocal

#print axioms AdjointLocal.ad_poly
