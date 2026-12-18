/-
  lib/EsymAltKLen.lean — T46 shared library: the number of roots of an exterior power,
    ln_altk     ln (Lambda^k L) = C (ln L) k     (binomial coefficient of lib/Binom, Pascal recursion)
    ln_alt2     ln (Lambda^2 L) = C (ln L) 2
    ln_gl4      Lambda^2 of four roots has six roots
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltK
import lib.Binom

namespace LibEsymAltKLen
open DetChain LibRing LibEsymAltK LibEsymSymDet LibBinom

section
variable {V : Type} (K : CRing V)

/-- **Lambda^k of n roots has C(n, k) roots.** -/
theorem ln_altk : ∀ (L : List V) (k : Nat), ln (altk K L k) = C (ln L) k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | x :: L, k + 1 => by
    show ln ((altk K L k).map (K.mul x) ++ altk K L (k + 1)) = C (ln L) k + C (ln L) (k + 1)
    rw [ln_app, ln_map, ln_altk L k, ln_altk L (k + 1)]

theorem ln_alt2 (L : List V) : ln (altk K L 2) = C (ln L) 2 := ln_altk K L 2

theorem ln_gl4 (a b c d : V) : ln (altk K [a, b, c, d] 2) = 6 := ln_altk K [a, b, c, d] 2
end

end LibEsymAltKLen

#print axioms LibEsymAltKLen.ln_altk
#print axioms LibEsymAltKLen.ln_alt2
#print axioms LibEsymAltKLen.ln_gl4
