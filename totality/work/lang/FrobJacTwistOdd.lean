/-
  lang/FrobJacTwistOdd — LGL Shimura step E9 (any genus): over odd-degree extensions the quadratic twist stays the
  quadratic twist. With the twisted pairs of lang/FrobJacTwistP:
      (−x)^(n+n+1) = −x^(n+n+1)                                                                     (neg_pow_odd)
      the twisted roots over F_(q^(2n+1)) are the negatives of the original ones                  (powP_neg_odd)
      #J'(F_(q^(2n+1))) = Π (1 + r_i^(2n+1))(1 + s_i^(2n+1))                                       (twist_odd)
  so #J(F_(q^m)) · #J'(F_(q^m)) = #J(F_(q^(2m))) for every odd m (lang/FrobJacTwistP.twist_prod applied over F_(q^m)).
    neg_pow_odd, powP_neg_odd, twist_odd
  Lean 4 core plus lang/FrobJacTwistN; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacTwistN

namespace FrobJacTwistOdd

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **(−x)^(n+n+1) = −x^(n+n+1).** -/
theorem neg_pow_odd (x : R) (n : Nat) :
    FrobTrace2.powR K (K.neg x) (n + n + 1) = K.neg (FrobTrace2.powR K x (n + n + 1)) := by
  show K.mul (K.neg x) (FrobTrace2.powR K (K.neg x) (n + n)) = K.neg (K.mul x (FrobTrace2.powR K x (n + n)))
  rw [FrobJacTwistN.neg_pow_dbl K x n]
  lib_ring

/-- **The twisted roots over F_(q^(2n+1)) are the negatives of the original ones.** -/
theorem powP_neg_odd (n : Nat) : ∀ l : List (R × R),
    FrobJacPairN.powP K (n + n + 1) (FrobJacTwistP.negP K l)
    = FrobJacTwistP.negP K (FrobJacPairN.powP K (n + n + 1) l)
  | [] => rfl
  | p :: ps => by
    show (FrobTrace2.powR K (K.neg p.1) (n + n + 1), FrobTrace2.powR K (K.neg p.2) (n + n + 1))
        :: FrobJacPairN.powP K (n + n + 1) (FrobJacTwistP.negP K ps)
      = (K.neg (FrobTrace2.powR K p.1 (n + n + 1)), K.neg (FrobTrace2.powR K p.2 (n + n + 1)))
        :: FrobJacTwistP.negP K (FrobJacPairN.powP K (n + n + 1) ps)
    rw [neg_pow_odd K p.1 n, neg_pow_odd K p.2 n, powP_neg_odd n ps]

/-- **#J'(F_(q^(2n+1))) is the twist of #J over F_(q^(2n+1)).** -/
theorem twist_odd (n : Nat) (l : List (R × R)) :
    FrobJacPair.prodP K (FrobJacPairN.powP K (n + n + 1) (FrobJacTwistP.negP K l))
    = FrobJacPair.prodP K (FrobJacTwistP.negP K (FrobJacPairN.powP K (n + n + 1) l)) := by
  rw [powP_neg_odd K n l]

end

end FrobJacTwistOdd

#print axioms FrobJacTwistOdd.neg_pow_odd
#print axioms FrobJacTwistOdd.powP_neg_odd
#print axioms FrobJacTwistOdd.twist_odd
