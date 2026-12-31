/-
  lang/FrobJacFE — LGL Shimura steps E8/E9 (any genus: the functional equation of the zeta numerator). For numbers
  a_1, …, a_g and q let P(T) = Π (1 − a_i T + q T^2) (prodZ). Without division: if q T U = 1 then
      (q T^2) (1 − a U + q U^2) = 1 − a T + q T^2                                                   (fe_factor)
      (q T^2)^g P(U) = P(T)                                                                         (fe)
  i.e. P(1/(qT)) q^g T^(2g) = P(T). With paired roots r_i s_i = q, a_i = r_i + s_i (lang/FrobJacPair) the factors
  split as (1 − r_i T)(1 − s_i T)                                                                    (zeta_pair)
  so P is the reverse characteristic polynomial of Frobenius on H^1.
    zf, prodZ, prodR, fe_factor, fe, zeta_pair
  Lean 4 core plus lang/FrobJacPair; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacPair

namespace FrobJacFE

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- 1 − a T + q T^2. -/
def zf (q a T : R) : R := K.add (K.add K.one (K.neg (K.mul a T))) (K.mul q (K.mul T T))

/-- P(T) = Π (1 − (r_i + s_i) T + q T^2). -/
def prodZ (q T : R) : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (zf K q (K.add p.1 p.2) T) (prodZ q T ps)

/-- Π (1 − r_i T)(1 − s_i T). -/
def prodR (T : R) : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (K.mul (K.add K.one (K.neg (K.mul p.1 T))) (K.add K.one (K.neg (K.mul p.2 T)))) (prodR T ps)

/-- **(q T^2) (1 − a U + q U^2) = 1 − a T + q T^2 when q T U = 1.** -/
theorem fe_factor (q a T U : R) (h : K.mul q (K.mul T U) = K.one) :
    K.mul (K.mul q (K.mul T T)) (zf K q a U) = zf K q a T := by
  show K.mul (K.mul q (K.mul T T)) (K.add (K.add K.one (K.neg (K.mul a U))) (K.mul q (K.mul U U)))
    = K.add (K.add K.one (K.neg (K.mul a T))) (K.mul q (K.mul T T))
  have e : K.mul (K.mul q (K.mul T T)) (K.add (K.add K.one (K.neg (K.mul a U))) (K.mul q (K.mul U U)))
      = K.add (K.add (K.add K.one (K.neg (K.mul a T))) (K.mul q (K.mul T T)))
          (K.mul (K.add (K.mul q (K.mul T U)) (K.neg K.one))
            (K.add (K.add (K.neg (K.mul a T)) (K.mul q (K.mul T U))) K.one)) := by
    lib_ring
  rw [e, h]
  lib_ring

/-- **(q T^2)^g P(U) = P(T) when q T U = 1.** -/
theorem fe (q T U : R) (h : K.mul q (K.mul T U) = K.one) : ∀ l : List (R × R),
    K.mul (FrobCountDbl.pw K (K.mul q (K.mul T T)) l.length) (prodZ K q U l) = prodZ K q T l
  | [] => by
    show K.mul K.one K.one = K.one
    lib_ring
  | p :: ps => by
    show K.mul (K.mul (K.mul q (K.mul T T)) (FrobCountDbl.pw K (K.mul q (K.mul T T)) ps.length))
        (K.mul (zf K q (K.add p.1 p.2) U) (prodZ K q U ps))
      = K.mul (zf K q (K.add p.1 p.2) T) (prodZ K q T ps)
    rw [← fe q T U h ps, ← fe_factor K q (K.add p.1 p.2) T U h]
    lib_ring

/-- **With r_i s_i = q, P(T) = Π (1 − r_i T)(1 − s_i T).** -/
theorem zeta_pair (q T : R) : ∀ l : List (R × R), FrobJacPair.allQ K q l → prodZ K q T l = prodR K T l
  | [], _ => rfl
  | p :: ps, h => by
    show K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p.1 p.2) T))) (K.mul q (K.mul T T))) (prodZ K q T ps)
      = K.mul (K.mul (K.add K.one (K.neg (K.mul p.1 T))) (K.add K.one (K.neg (K.mul p.2 T)))) (prodR K T ps)
    rw [zeta_pair q T ps h.2, ← h.1]
    lib_ring

end

end FrobJacFE

#print axioms FrobJacFE.zf
#print axioms FrobJacFE.prodZ
#print axioms FrobJacFE.prodR
#print axioms FrobJacFE.fe_factor
#print axioms FrobJacFE.fe
#print axioms FrobJacFE.zeta_pair
