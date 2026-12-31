/-
  lang/FrobCurveN — LGL Shimura step E9 (any genus, every n: points of the curve). By the Lefschetz trace formula
  the curve has N_n = 1 + q^n − Σ (r_i^n + s_i^n) points over F_(q^n). For paired roots r_i s_i = q with
  a_i = r_i + s_i (lang/FrobJacPair), lang/FrobJacPairTr gives r_i^n + s_i^n = s_n(a_i, q), so
      Σ (r_i^n + s_i^n) = Σ s_n(a_i, q)                                                            (sum_pow)
      N_n = 1 + q^n − Σ s_n(a_i, q)                                                                 (curve_count_n)
  i.e. the counts of the curve over all F_(q^n) are determined by q and a_1, …, a_g (as for the Jacobian,
  lang/FrobJacPairTr).
    sumP, sumS, nC, sum_pow, curve_count_n
  Lean 4 core plus lang/FrobJacPairTr; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacPairTr

namespace FrobCurveN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- Σ (r_i + s_i). -/
def sumP : List (R × R) → R
  | [] => K.zero
  | p :: ps => K.add (K.add p.1 p.2) (sumP ps)

/-- Σ s_n(a_i, q). -/
def sumS (q : R) (n : Nat) : List (R × R) → R
  | [] => K.zero
  | p :: ps => K.add (FrobTrace2.sN K (K.add p.1 p.2) q n) (sumS q n ps)

/-- the Lefschetz count 1 + q^n − Σ (r_i^n + s_i^n). -/
def nC (q : R) (n : Nat) (l : List (R × R)) : R :=
  K.add (K.add K.one (FrobTrace2.powR K q n)) (K.neg (sumP K (FrobJacPairN.powP K n l)))

/-- **Σ (r_i^n + s_i^n) = Σ s_n(a_i, q).** -/
theorem sum_pow (q : R) (n : Nat) : ∀ l : List (R × R), FrobJacPair.allQ K q l →
    sumP K (FrobJacPairN.powP K n l) = sumS K q n l
  | [], _ => rfl
  | p :: ps, h => by
    show K.add (K.add (FrobTrace2.powR K p.1 n) (FrobTrace2.powR K p.2 n)) (sumP K (FrobJacPairN.powP K n ps))
      = K.add (FrobTrace2.sN K (K.add p.1 p.2) q n) (sumS K q n ps)
    rw [sum_pow q n ps h.2, ← h.1, FrobJacPairTr.root_trace K p.1 p.2 n]

/-- **N_n = 1 + q^n − Σ s_n(a_i, q).** -/
theorem curve_count_n (q : R) (n : Nat) (l : List (R × R)) (h : FrobJacPair.allQ K q l) :
    nC K q n l = K.add (K.add K.one (FrobTrace2.powR K q n)) (K.neg (sumS K q n l)) := by
  show K.add (K.add K.one (FrobTrace2.powR K q n)) (K.neg (sumP K (FrobJacPairN.powP K n l)))
    = K.add (K.add K.one (FrobTrace2.powR K q n)) (K.neg (sumS K q n l))
  rw [sum_pow K q n l h]

end

end FrobCurveN

#print axioms FrobCurveN.sumP
#print axioms FrobCurveN.sumS
#print axioms FrobCurveN.nC
#print axioms FrobCurveN.sum_pow
#print axioms FrobCurveN.curve_count_n
