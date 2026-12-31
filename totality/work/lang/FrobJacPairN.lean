/-
  lang/FrobJacPairN — LGL Shimura steps E8/E9 (any genus, every n). Pairs of Frobenius roots with r_i s_i = q give
  pairs (r_i^n, s_i^n) with r_i^n s_i^n = q^n (allQ_pow), so by lang/FrobJacPair, with a_i(n) = r_i^n + s_i^n,
      #J(F_(q^n)) = Π (1 − r_i^n)(1 − s_i^n) = Π (1 + q^n − a_i(n))                                (jac_pair_n)
      det F^n = q^(n g)                                                                             (det_pair_n)
    powR_mul, powP, allQ_pow, jac_pair_n, det_pair_n
  Lean 4 core plus lang/FrobJacPair, lang/FrobCountDblTr; proofs by structural recursion, no axioms.
-/
import lang.FrobJacPair
import lang.FrobCountDblTr

namespace FrobJacPairN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **x^n y^n = (x y)^n.** -/
theorem powR_mul (x y : R) (n : Nat) :
    K.mul (FrobTrace2.powR K x n) (FrobTrace2.powR K y n) = FrobTrace2.powR K (K.mul x y) n := by
  rw [← FrobCountDblTr.pw_powR K x n, ← FrobCountDblTr.pw_powR K y n, ← FrobCountDblTr.pw_powR K (K.mul x y) n]
  exact FrobCountDbl.pw_mul K x y n

/-- the pairs of n-th powers. -/
def powP (n : Nat) : List (R × R) → List (R × R)
  | [] => []
  | p :: ps => (FrobTrace2.powR K p.1 n, FrobTrace2.powR K p.2 n) :: powP n ps

/-- **The n-th powers pair to q^n.** -/
theorem allQ_pow (q : R) (n : Nat) : ∀ l : List (R × R),
    FrobJacPair.allQ K q l → FrobJacPair.allQ K (FrobTrace2.powR K q n) (powP K n l)
  | [], _ => True.intro
  | p :: ps, h => by
    refine ⟨?_, allQ_pow q n ps h.2⟩
    show K.mul (FrobTrace2.powR K p.1 n) (FrobTrace2.powR K p.2 n) = FrobTrace2.powR K q n
    rw [powR_mul K p.1 p.2 n, h.1]

theorem length_powP (n : Nat) : ∀ l : List (R × R), (powP K n l).length = l.length
  | [] => rfl
  | _ :: ps => congrArg Nat.succ (length_powP n ps)

/-- **#J(F_(q^n)) = Π (1 + q^n − a_i(n)).** -/
theorem jac_pair_n (q : R) (n : Nat) (l : List (R × R)) (h : FrobJacPair.allQ K q l) :
    FrobJacPair.prodP K (powP K n l) = FrobJacPair.prodA K (FrobTrace2.powR K q n) (powP K n l) :=
  FrobJacPair.jac_pair K (FrobTrace2.powR K q n) (powP K n l) (allQ_pow K q n l h)

/-- **det F^n = (q^n)^g.** -/
theorem det_pair_n (q : R) (n : Nat) (l : List (R × R)) (h : FrobJacPair.allQ K q l) :
    FrobJacPair.prodM K (powP K n l) = FrobCountDbl.pw K (FrobTrace2.powR K q n) l.length := by
  rw [← length_powP K n l]
  exact FrobJacPair.det_pair K (FrobTrace2.powR K q n) (powP K n l) (allQ_pow K q n l h)

end

end FrobJacPairN

#print axioms FrobJacPairN.powR_mul
#print axioms FrobJacPairN.powP
#print axioms FrobJacPairN.allQ_pow
#print axioms FrobJacPairN.length_powP
#print axioms FrobJacPairN.jac_pair_n
#print axioms FrobJacPairN.det_pair_n
