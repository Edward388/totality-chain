/-
  lang/FrobJacTwistN — LGL Shimura step E9 (any genus): the quadratic twist becomes isomorphic over F_(q^2), so over
  every even-degree extension it has the same zeta data. With the twisted pairs (−r_i, −s_i) of lang/FrobJacTwistP:
      (−x)^(n+n) = x^(n+n)                                                                          (neg_pow_dbl)
      the twisted roots over F_(q^(2n)) equal the original ones                                    (powP_neg_dbl)
      #J'(F_(q^(2n))) = #J(F_(q^(2n)))                                                              (twist_even)
    neg_pow_dbl, powP_neg_dbl, twist_even
  Lean 4 core plus lang/FrobJacTwistP, lang/FrobJacDblN; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacTwistP
import lang.FrobJacDblN

namespace FrobJacTwistN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **(−x)^(n+n) = x^(n+n).** -/
theorem neg_pow_dbl (x : R) (n : Nat) : FrobTrace2.powR K (K.neg x) (n + n) = FrobTrace2.powR K x (n + n) := by
  have e : K.mul (K.neg x) (K.neg x) = K.mul x x := by lib_ring
  rw [FrobJacDblN.powR_dbl K (K.neg x) n, FrobJacDblN.powR_dbl K x n,
    FrobJacPairN.powR_mul K (K.neg x) (K.neg x) n, FrobJacPairN.powR_mul K x x n, e]

/-- **The twisted roots over F_(q^(2n)) are the original ones.** -/
theorem powP_neg_dbl (n : Nat) : ∀ l : List (R × R),
    FrobJacPairN.powP K (n + n) (FrobJacTwistP.negP K l) = FrobJacPairN.powP K (n + n) l
  | [] => rfl
  | p :: ps => by
    show (FrobTrace2.powR K (K.neg p.1) (n + n), FrobTrace2.powR K (K.neg p.2) (n + n))
        :: FrobJacPairN.powP K (n + n) (FrobJacTwistP.negP K ps)
      = (FrobTrace2.powR K p.1 (n + n), FrobTrace2.powR K p.2 (n + n)) :: FrobJacPairN.powP K (n + n) ps
    rw [neg_pow_dbl K p.1 n, neg_pow_dbl K p.2 n, powP_neg_dbl n ps]

/-- **#J'(F_(q^(2n))) = #J(F_(q^(2n))).** -/
theorem twist_even (n : Nat) (l : List (R × R)) :
    FrobJacPair.prodP K (FrobJacPairN.powP K (n + n) (FrobJacTwistP.negP K l))
    = FrobJacPair.prodP K (FrobJacPairN.powP K (n + n) l) := by
  rw [powP_neg_dbl K n l]

end

end FrobJacTwistN

#print axioms FrobJacTwistN.neg_pow_dbl
#print axioms FrobJacTwistN.powP_neg_dbl
#print axioms FrobJacTwistN.twist_even
