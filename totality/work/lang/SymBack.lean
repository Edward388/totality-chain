/-
  lang/SymBack — T49 (assembly tool): **undoing the exponent d⁻¹ of a conjugate symbol**.
  If z^ℓ = 1 and (z^S)^(e) = z^K with e·d ≡ 1 (mod ℓ), then z^S = z^(K·d): raise both sides to d and reduce the
  exponent e·d modulo ℓ (GEval.pw_md).
    back
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GEval
import lang.TwoPower
import lang.SymB1
import lib.RingTac

namespace SymBack

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

/-- **z^S = z^(K·d)** from (z^S)^e = z^K and e·d = 1 in ℤ/ℓ. -/
theorem back {T : Type} (F : CRing T) (m : Nat) (z : T) (hz : pw F z (m + 1) = F.one) (S K : Nat) (e d : Zp m)
    (hed : (ring m).mul e d = (ring m).one) (h : pw F (pw F z S) e.val = pw F z K) :
    pw F z S = pw F z (K * d.val) := by
  have hX : pw F (pw F z S) (m + 1) = F.one := by
    rw [SymB1.pw_pw_comm F z S (m + 1), hz]
    exact SymG.one_pw F S
  have h1 : ((ring m).mul e d).val = md m (e.val * d.val) := rfl
  calc pw F z S = pw F (pw F z S) ((ring m).one.val) := by
        rw [show (ring m).one.val = md m 1 from rfl, GEval.pw_md F m _ hX 1]
        show pw F z S = F.mul F.one (pw F z S)
        lib_ring
    _ = pw F (pw F z S) (e.val * d.val) := by rw [← hed, h1, GEval.pw_md F m _ hX]
    _ = pw F z (K * d.val) := by rw [← TwoPower.pwpow, h, TwoPower.pwpow]

end SymBack

#print axioms SymBack.back
