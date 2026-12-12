/-
  ym/CorrFact — T27, cycle 80 (strong-coupling decay of correlations, step 1): factorisation when p's component misses q.
  For the observable U_p U_q (boundary vector p + q) sweep the component C of a surface S from p alone; if the swept
  support misses q, the term of S factors:
      GM t (p + q) P S = GM t p P C · GM t q P (S \ C)
  (the component carries ∂ = p, the rest carries ∂ = q).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaTwo

namespace CorrFact

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cCov S2cSplit S2cDec

section Main
variable {R : Type} (K : DetChain.CRing R)

/-- **If the component swept from p misses q, the (p + q)-term factors into a p-term and a q-term.** -/
theorem GM_fact2 (t : R) (p q : List Nat) (P : List (List Nat)) (S : List Bool) (hm : P.length = S.length)
    (hq : avoid (iter P S p P.length).2 q) :
    GM K t (zadd p q) P S = K.mul (GM K t p P (iter P S p P.length).1) (GM K t q P (diffB S (iter P S p P.length).1)) := by
  have hC : (iter P S p P.length).1.length = P.length := iter_len P S p hm _
  have hSC : S.length = (iter P S p P.length).1.length := by rw [hC, hm]
  have hle := iter_le P S p hm P.length
  have hcl := comp_closed P S p hm
  have hcov := iter_cov P S p P.length
  generalize (iter P S p P.length).1 = C at hC hSC hle hcl hcov ⊢
  generalize (iter P S p P.length).2 = sp at hcl hcov hq
  rw [GM_eq K t (zadd p q) P S hm, GM_eq K t p P C hC.symm, GM_eq K t q P (diffB S C) (by rw [len_diffB S C hSC, hm]),
    cnt_split S C hSC hle, pwR_add]
  have hsel : selS (zadd p q) P S = zadd (selS p P C) (selS q P (diffB S C)) := by
    rw [← zadd_nil_r (zadd p q), selS_split (zadd p q) [] P S C hm hSC hle, selS_shift p q P C,
      show selS q P (diffB S C) = zadd (selS [] P (diffB S C)) q from selS_shift [] q P (diffB S C),
      zadd_assoc, zadd_comm q]
  have hd : disj (selS p P C) (selS q P (diffB S C)) :=
    disj_of sp _ _ (cov_selS sp p P C hcov.1 hcov.2) (avoid_selS sp q P _ hq (rest_of_closed P S C sp hcl))
  rw [hsel, evenAll_disj _ _ hd, ind_and]
  generalize pwR K t (cnt C) = A
  generalize pwR K t (cnt (diffB S C)) = B
  generalize ind K (evenAll (selS p P C)) = X
  generalize ind K (evenAll (selS q P (diffB S C))) = Y
  rw [K.mul_assoc, ← K.mul_assoc B, K.mul_comm B X, K.mul_assoc X, ← K.mul_assoc A]

end Main

end CorrFact

#print axioms CorrFact.GM_fact2
