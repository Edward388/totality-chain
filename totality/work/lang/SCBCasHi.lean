/-
  lang/SCBCasHi — SC_MAP step S11-B5o: the eigenvalue of X = Λ L + L Λ on the far end L^(s+t) p of the string.
  For k = s + 2t, lang/SCBCasStr.cas_string gives X L^(s+t) p = (c_(s+t) + c_(s+t−1)) L^(s+t) p, and this scalar is
  again μ_t = 2t(t + s + 1) + s (cas_hi), the same as on w_t = L^t p (SCBCasStr.cas_lo): X takes the same eigenvalue
  on w_t and on L^s w_t, as lang/SCBSepGen.lefB_of_eig requires.
    cas_hi
  Lean 4 core plus lang/SCBCasStr; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBCasStr

namespace SCBCasHi

open DetChain LibRing
open SCBEig (ofN ofN_add)
open SCBCasEig (muC)
open SCBCasStr (cE cP ofN_mul two_eq muC_form)

section
variable {R : Type} (K : CRing R)

/-- **for k = s + 2t the eigenvalue of X on L^(s+t) p is μ_t.** -/
theorem cas_hi : ∀ s t, K.add (cE K (s + t) (s + 2 * t)) (cP K (s + 2 * t) (s + t)) = muC K s t
  | 0, 0 => by
    show K.add (K.mul (K.add K.zero K.one) (K.add K.zero (K.neg K.zero))) K.zero = muC K 0 0
    rw [muC_form K 0 0]
    show _ = K.add (K.mul (K.mul (K.add K.one K.one) K.zero) (K.add (K.add K.zero K.zero) K.one)) K.zero
    lib_ring
  | s + 1, 0 => by
    rw [muC_form K (s + 1) 0]
    show K.add (K.mul (K.add (K.add (ofN K s) K.one) K.one) (K.add (K.add (ofN K s) K.one) (K.neg (K.add (ofN K s) K.one))))
        (K.mul (K.add (ofN K s) K.one) (K.add (K.add (ofN K s) K.one) (K.neg (ofN K s))))
      = K.add (K.mul (K.mul (K.add K.one K.one) K.zero) (K.add (K.add K.zero (K.add (ofN K s) K.one)) K.one))
          (K.add (ofN K s) K.one)
    lib_ring
  | s, t + 1 => by
    rw [muC_form K s (t + 1)]
    show K.add (K.mul (K.add (ofN K (s + (t + 1))) K.one) (K.add (ofN K (s + 2 * (t + 1))) (K.neg (ofN K (s + (t + 1))))))
        (K.mul (K.add (ofN K (s + t)) K.one) (K.add (ofN K (s + 2 * (t + 1))) (K.neg (ofN K (s + t))))) = _
    rw [ofN_add K s (t + 1), ofN_add K s t, ofN_add K s (2 * (t + 1)), ofN_mul K 2 (t + 1), two_eq K,
      show ofN K (t + 1) = K.add (ofN K t) K.one from rfl]
    lib_ring

end

end SCBCasHi

#print axioms SCBCasHi.cas_hi
