/-
  lang/FrobJacG — LGL Shimura step E9 (any genus: the order of the Jacobian from the paired roots). For a curve of
  genus g the 2g Frobenius roots come in pairs (α_i, β_i) with α_i β_i = q (lang/FrobFunEq2 for g = 2). With
  P(T) = Π (T − root) (lang/FrobZeta2.prodL) and t_i = α_i + β_i,
      P(1) = Π_i (1 + q − t_i)                                                                   (jac_pairs)
  so #J(F_q) = P(1) is the product over the pairs of 1 + q − t_i, the point count of the elliptic factor with trace t_i
  (for g = 1 this is #E(F_q) = 1 + q − t). Here flat lists the roots α_1, β_1, α_2, β_2, ….
    flat, PairsOK, jprod, m1, jac_pairs
  Lean 4 core plus lang/FrobZeta2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobZeta2

namespace FrobJacG

open DetChain LibRing FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- the roots α_1, β_1, α_2, β_2, …. -/
def flat : List (R × R) → List R
  | [] => []
  | p :: t => p.1 :: p.2 :: flat t

/-- every pair multiplies to q. -/
def PairsOK (q : R) : List (R × R) → Prop
  | [] => True
  | p :: t => K.mul p.1 p.2 = q ∧ PairsOK q t

/-- Π (1 + q − t_i). -/
def jprod (q : R) : List (R × R) → R
  | [] => K.one
  | p :: t => K.mul (K.add (K.add K.one q) (K.neg (K.add p.1 p.2))) (jprod q t)

theorem m1 (a b c : R) : K.mul (K.add K.one (K.neg a)) (K.mul (K.add K.one (K.neg b)) c)
    = K.mul (K.add (K.add K.one (K.mul a b)) (K.neg (K.add a b))) c := by lib_ring

/-- **P(1) = Π (1 + q − t_i).** -/
theorem jac_pairs (q : R) : ∀ ps : List (R × R), PairsOK K q ps → prodL K K.one (flat ps) = jprod K q ps
  | [], _ => rfl
  | p :: t, h => by
    have h' : K.mul p.1 p.2 = q ∧ PairsOK K q t := h
    show K.mul (K.add K.one (K.neg p.1)) (K.mul (K.add K.one (K.neg p.2)) (prodL K K.one (flat t)))
      = K.mul (K.add (K.add K.one q) (K.neg (K.add p.1 p.2))) (jprod K q t)
    rw [m1 K p.1 p.2 _, h'.1, jac_pairs q t h'.2]

end

end FrobJacG

#print axioms FrobJacG.flat
#print axioms FrobJacG.PairsOK
#print axioms FrobJacG.jprod
#print axioms FrobJacG.m1
#print axioms FrobJacG.jac_pairs
