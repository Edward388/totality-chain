/-
  lang/PhzPw — T49 (O3') (v3): **evaluation of powers and of the product B**: φ_z(v^n) = φ_z(v)^n, and
  φ_z(AbsPair.Bp entries) = Π φ_z(x)^a φ_z(y)^b (z^ℓ = 1).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.AbsPair
import lang.CycEis

namespace PhzPw

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable {S : Type} (E : CRing S) (m : Nat) (z : S) (hz : pw E z (m + 1) = E.one)

include hz in
theorem phz_pw (v : V Int (m + 1)) : ∀ n, CycEis.phz E m z (pw (gring LibInt.intR m) v n) = pw E (CycEis.phz E m z v) n
  | 0 => CycEis.phz_one E m z
  | n + 1 => by
    show CycEis.phz E m z ((gring LibInt.intR m).mul (pw (gring LibInt.intR m) v n) v)
      = E.mul (pw E (CycEis.phz E m z v) n) (CycEis.phz E m z v)
    rw [CycEis.phz_mul E m z hz, phz_pw v n]

def evBp : List (V Int (m + 1) × V Int (m + 1) × Nat × Nat) → S
  | [] => E.one
  | e :: es => E.mul (E.mul (pw E (CycEis.phz E m z e.1) e.2.2.1) (pw E (CycEis.phz E m z e.2.1) e.2.2.2)) (evBp es)

include hz in
theorem phz_Bp : ∀ es, CycEis.phz E m z (AbsPair.Bp (gring LibInt.intR m) es) = evBp E m z es
  | [] => CycEis.phz_one E m z
  | e :: es => by
    show CycEis.phz E m z ((gring LibInt.intR m).mul ((gring LibInt.intR m).mul (pw (gring LibInt.intR m) e.1 e.2.2.1)
        (pw (gring LibInt.intR m) e.2.1 e.2.2.2)) (AbsPair.Bp (gring LibInt.intR m) es))
      = E.mul (E.mul (pw E (CycEis.phz E m z e.1) e.2.2.1) (pw E (CycEis.phz E m z e.2.1) e.2.2.2)) (evBp E m z es)
    rw [CycEis.phz_mul E m z hz, CycEis.phz_mul E m z hz, phz_pw E m z hz, phz_pw E m z hz, phz_Bp es]

end PhzPw

#print axioms PhzPw.phz_pw
#print axioms PhzPw.phz_Bp
