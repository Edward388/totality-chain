/-
  lang/FrobJacZetaN — LGL Shimura steps E8/E9 (any genus, every n): the zeta numerator over F_(q^n). For paired roots
  r_i s_i = q with a_i = r_i + s_i, the numerator over F_(q^n) (roots r_i^n, s_i^n) is
      Π (1 − r_i^n T)(1 − s_i^n T) = Π (1 − s_n(a_i, q) T + q^n T^2)                               (zeta_n)
  so P_n has the same shape as P with a_i replaced by s_n(a_i, q) (lang/FrobJacPairTr) and q by q^n, and it
  satisfies the functional equation of lang/FrobJacFE over F_(q^n)                                  (fe_n)
    prodZn, zeta_n, fe_n
  Lean 4 core plus lang/FrobJacFE, lang/FrobJacPairTr; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacFE
import lang.FrobJacPairTr

namespace FrobJacZetaN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- Π (1 − s_n(a_i, q) T + q^n T^2). -/
def prodZn (q : R) (n : Nat) (T : R) : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (FrobJacFE.zf K (FrobTrace2.powR K q n) (FrobTrace2.sN K (K.add p.1 p.2) q n) T) (prodZn q n T ps)

/-- **Π (1 − r_i^n T)(1 − s_i^n T) = Π (1 − s_n(a_i, q) T + q^n T^2).** -/
theorem zeta_n (q : R) (n : Nat) (T : R) : ∀ l : List (R × R), FrobJacPair.allQ K q l →
    FrobJacFE.prodR K T (FrobJacPairN.powP K n l) = prodZn K q n T l
  | [], _ => rfl
  | p :: ps, h => by
    show K.mul (K.mul (K.add K.one (K.neg (K.mul (FrobTrace2.powR K p.1 n) T)))
          (K.add K.one (K.neg (K.mul (FrobTrace2.powR K p.2 n) T))))
        (FrobJacFE.prodR K T (FrobJacPairN.powP K n ps))
      = K.mul (K.add (K.add K.one (K.neg (K.mul (FrobTrace2.sN K (K.add p.1 p.2) q n) T)))
          (K.mul (FrobTrace2.powR K q n) (K.mul T T))) (prodZn K q n T ps)
    rw [zeta_n q n T ps h.2, ← h.1, ← FrobJacPairTr.root_trace K p.1 p.2 n, ← FrobJacPairN.powR_mul K p.1 p.2 n]
    lib_ring

/-- the same numerator as a prodZ of lang/FrobJacFE. -/
def pairsN (q : R) (n : Nat) : List (R × R) → List (R × R)
  | [] => []
  | p :: ps => (FrobTrace2.sN K (K.add p.1 p.2) q n, K.zero) :: pairsN q n ps

theorem prodZn_eq (q : R) (n : Nat) (T : R) : ∀ l : List (R × R),
    prodZn K q n T l = FrobJacFE.prodZ K (FrobTrace2.powR K q n) T (pairsN K q n l)
  | [] => rfl
  | p :: ps => by
    show K.mul (FrobJacFE.zf K (FrobTrace2.powR K q n) (FrobTrace2.sN K (K.add p.1 p.2) q n) T) (prodZn K q n T ps)
      = K.mul (FrobJacFE.zf K (FrobTrace2.powR K q n) (K.add (FrobTrace2.sN K (K.add p.1 p.2) q n) K.zero) T)
          (FrobJacFE.prodZ K (FrobTrace2.powR K q n) T (pairsN K q n ps))
    rw [← prodZn_eq q n T ps]
    show K.mul (K.add (K.add K.one (K.neg (K.mul (FrobTrace2.sN K (K.add p.1 p.2) q n) T)))
          (K.mul (FrobTrace2.powR K q n) (K.mul T T))) (prodZn K q n T ps)
      = K.mul (K.add (K.add K.one (K.neg (K.mul (K.add (FrobTrace2.sN K (K.add p.1 p.2) q n) K.zero) T)))
          (K.mul (FrobTrace2.powR K q n) (K.mul T T))) (prodZn K q n T ps)
    lib_ring

theorem length_pairsN (q : R) (n : Nat) : ∀ l : List (R × R), (pairsN K q n l).length = l.length
  | [] => rfl
  | _ :: ps => congrArg Nat.succ (length_pairsN q n ps)

/-- **Functional equation over F_(q^n): (q^n T^2)^g P_n(U) = P_n(T) when q^n T U = 1.** -/
theorem fe_n (q : R) (n : Nat) (T U : R) (h : K.mul (FrobTrace2.powR K q n) (K.mul T U) = K.one) (l : List (R × R)) :
    K.mul (FrobCountDbl.pw K (K.mul (FrobTrace2.powR K q n) (K.mul T T)) l.length) (prodZn K q n U l) = prodZn K q n T l := by
  rw [prodZn_eq K q n U l, prodZn_eq K q n T l, ← length_pairsN K q n l]
  exact FrobJacFE.fe K (FrobTrace2.powR K q n) T U h (pairsN K q n l)

end

end FrobJacZetaN

#print axioms FrobJacZetaN.prodZn
#print axioms FrobJacZetaN.zeta_n
#print axioms FrobJacZetaN.pairsN
#print axioms FrobJacZetaN.prodZn_eq
#print axioms FrobJacZetaN.length_pairsN
#print axioms FrobJacZetaN.fe_n
