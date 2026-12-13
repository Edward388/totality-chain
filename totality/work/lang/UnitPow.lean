/-
  lang/UnitPow — inverses modulo ℓ^N as a function of N, without choice (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-8d4).
  From one Bézout identity a U + b ℓ = 1, the geometric sums geo x N = 1 + x + … + x^(N−1) of x = b ℓ give
      (1 − x) · geo x N = 1 − x^N                                                               (geo_spec)
      (a · geo (b ℓ) N) · U = 1 + ℓ^N · (−b^N)                                                  (unit_inv)
  so u′_N = a · geo (b ℓ) N is an inverse of U modulo ℓ^N for every N at once. In the layer ℤ[y]/(G) this is the
  hypothesis hu of lang/LayerRho.conj_seq, from the integer identity a U + b ℓ = 1 (lang/ValSplit.unit_mod)
  mapped by ι (layer_unit_inv).
    geo, geo_spec, unit_inv, layer_unit_inv
  Lean 4 core plus lang/UnitNil, lang/AdjRootZ, lang/LocDich; proofs by hand (lib_ring), no axioms.
-/
import lang.UnitNil
import lang.AdjRootZ
import lang.LocDich
import lib.RingTac

namespace UnitPow

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)

section
variable {R : Type} (K : CRing R)

/-- the geometric sum 1 + x + … + x^(N−1). -/
def geo (x : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add K.one (K.mul x (geo x N))

/-- **(1 − x) (1 + x + … + x^(N−1)) = 1 − x^N.** -/
theorem geo_spec (x : R) : ∀ N, K.mul (K.add K.one (K.neg x)) (geo K x N) = K.add K.one (K.neg (pw K x N))
  | 0 => by
    show K.mul (K.add K.one (K.neg x)) K.zero = K.add K.one (K.neg K.one)
    lib_ring
  | N + 1 => by
    have ih := geo_spec x N
    have e : K.mul (K.add K.one (K.neg x)) (geo K x (N + 1))
        = K.add (K.add K.one (K.neg x)) (K.mul x (K.mul (K.add K.one (K.neg x)) (geo K x N))) := by
      show K.mul (K.add K.one (K.neg x)) (K.add K.one (K.mul x (geo K x N))) = _
      lib_ring
    rw [e, ih]
    show _ = K.add K.one (K.neg (K.mul (pw K x N) x))
    lib_ring

/-- **an inverse of U modulo ℓ^N for every N from one Bézout identity.** -/
theorem unit_inv (a U b l : R) (hab : K.add (K.mul a U) (K.mul b l) = K.one) (N : Nat) :
    K.mul (K.mul a (geo K (K.mul b l) N)) U = K.add K.one (K.mul (pw K l N) (K.neg (pw K b N))) := by
  have e1 : K.mul a U = K.add K.one (K.neg (K.mul b l)) := by
    rw [← hab]
    lib_ring
  have e2 : K.mul (K.mul a (geo K (K.mul b l) N)) U = K.mul (K.mul a U) (geo K (K.mul b l) N) := by lib_ring
  rw [e2, e1, geo_spec, UnitNil.pw_mul' K b l N]
  lib_ring

end

/-- **in the layer: u′_N = ι(a) · geo (ι(b) ι(ℓ)) N inverts ι(U) modulo ℓ^N.** -/
theorem layer_unit_inv (g : List Int) (a U b : Int) (L : Nat) (hab : a * U + b * Int.ofNat L = 1) (N : Nat) :
    Exists fun t : QT intR intZT g =>
      (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f a)
          (geo (qRing intR intZT g) ((qRing intR intZT g).mul ((iota intR intZT g).f b) ((iota intR intZT g).f (Int.ofNat L))) N))
        ((iota intR intZT g).f U)
      = (qRing intR intZT g).add (qRing intR intZT g).one
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) N) t) := by
  have h1 : (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f a) ((iota intR intZT g).f U))
      ((qRing intR intZT g).mul ((iota intR intZT g).f b) ((iota intR intZT g).f (Int.ofNat L))) = (qRing intR intZT g).one := by
    rw [← (iota intR intZT g).mul, ← (iota intR intZT g).mul, ← (iota intR intZT g).add, ← (iota intR intZT g).one]
    exact congrArg (iota intR intZT g).f hab
  exact ⟨_, unit_inv (qRing intR intZT g) _ _ _ _ h1 N⟩

end UnitPow

#print axioms UnitPow.geo
#print axioms UnitPow.geo_spec
#print axioms UnitPow.unit_inv
#print axioms UnitPow.layer_unit_inv
