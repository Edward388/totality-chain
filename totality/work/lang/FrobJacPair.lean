/-
  lang/FrobJacPair — LGL Shimura steps E8/E9 (any genus: the Weil pairing of Frobenius roots). If the 2g Frobenius
  roots come in pairs (r_i, s_i) with r_i s_i = q (the functional equation, lang/VerschDual for g = 1), then with
  a_i = r_i + s_i:
      Π (1 − r_i)(1 − s_i) = Π (1 + q − a_i)                                                        (jac_pair)
      Π r_i s_i = q^g                                                                               (det_pair)
  so #J(F_q) = Π (1 + q − a_i) (the genus-g form of #E = 1 + q − a) and det F = q^g on H^1.
    allQ, prodP, prodA, prodM, jac_pair, det_pair
  Lean 4 core plus lang/FrobCountDbl; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobCountDbl

namespace FrobJacPair

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- every pair multiplies to q. -/
def allQ (q : R) : List (R × R) → Prop
  | [] => True
  | p :: ps => K.mul p.1 p.2 = q ∧ allQ q ps

/-- Π (1 − r_i)(1 − s_i). -/
def prodP : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (K.mul (K.add K.one (K.neg p.1)) (K.add K.one (K.neg p.2))) (prodP ps)

/-- Π (1 + q − (r_i + s_i)). -/
def prodA (q : R) : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (K.add (K.add K.one q) (K.neg (K.add p.1 p.2))) (prodA q ps)

/-- Π r_i s_i. -/
def prodM : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (K.mul p.1 p.2) (prodM ps)

/-- **#J(F_q) = Π (1 + q − a_i).** -/
theorem jac_pair (q : R) : ∀ l : List (R × R), allQ K q l → prodP K l = prodA K q l
  | [], _ => rfl
  | p :: ps, h => by
    show K.mul (K.mul (K.add K.one (K.neg p.1)) (K.add K.one (K.neg p.2))) (prodP K ps)
      = K.mul (K.add (K.add K.one q) (K.neg (K.add p.1 p.2))) (prodA K q ps)
    rw [jac_pair q ps h.2, ← h.1]
    lib_ring

/-- **det F = q^g.** -/
theorem det_pair (q : R) : ∀ l : List (R × R), allQ K q l → prodM K l = FrobCountDbl.pw K q l.length
  | [], _ => rfl
  | p :: ps, h => by
    show K.mul (K.mul p.1 p.2) (prodM K ps) = K.mul q (FrobCountDbl.pw K q ps.length)
    rw [det_pair q ps h.2, h.1]

end

end FrobJacPair

#print axioms FrobJacPair.allQ
#print axioms FrobJacPair.prodP
#print axioms FrobJacPair.prodA
#print axioms FrobJacPair.prodM
#print axioms FrobJacPair.jac_pair
#print axioms FrobJacPair.det_pair
