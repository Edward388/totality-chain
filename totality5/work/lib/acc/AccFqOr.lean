/-
  lib/acc/AccFqOr.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): the bad seeds of one OR
  approximation with short seeds. A seed is a t-tuple τ of field pairs; its coefficient vectors are vecA x y for
  (x, y) ∈ τ, and the Razborov–Smolensky OR test anyR p b (vectors) is false exactly when every round fails
  (anyR_short). So, for inputs b with some entry true, the number of bad seeds in the explicit seed list
  tupL (prodL els els) t is F^t with F + |els| ≤ |b| · |els| + |els| · p^e (or_short_bad).
    vecsT, anyR_short         vectors of a seed tuple; anyR false  ⇔  every round fails
    or_short_bad              Σ_τ [anyR p b (vecsT τ) = false] = F^t,  F + |els| ≤ |b| |els| + |els| p^e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqRounds
import lib.acc.AccOrRS

namespace LibAccFqOr
open DetChain LibRing LibPoly LibDist LibAccSmallBias LibAccFqVec LibAccFqFail LibAccFqRounds LibAccOrRS LibAccMultilin
  LibAccFermatInd LibAccRSCount

variable {R : Type} [DecidableEq R] (K : CRing R) (k E : Nat)

/-- the coefficient vectors of a seed tuple for inputs of length n. -/
def vecsT (n : Nat) : List (R × R) → List (List Nat)
  | [] => []
  | pr :: τ => vecA K k E pr.1 pr.2 0 n :: vecsT n τ

/-- **The OR test is false exactly when every round fails.** -/
theorem anyR_short (bs : List Bool) : ∀ τ : List (R × R),
    (!anyR (k + 1) bs (vecsT K k E bs.length τ)) = allB (fun pr => failB K k E bs pr.1 pr.2) τ
  | [] => rfl
  | pr :: τ => by
    show (!(modB (k + 1) (dotB bs (vecA K k E pr.1 pr.2 0 bs.length)) || anyR (k + 1) bs (vecsT K k E bs.length τ))) =
      (failB K k E bs pr.1 pr.2 && allB (fun pr => failB K k E bs pr.1 pr.2) τ)
    rw [← anyR_short bs τ]
    show _ = ((!modB (k + 1) (dotB bs (vecA K k E pr.1 pr.2 0 bs.length))) && _)
    cases modB (k + 1) (dotB bs (vecA K k E pr.1 pr.2 0 bs.length)) <;> rfl

section
variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hp hc hK h10 in
/-- **Bad short seeds of one OR gate.** -/
theorem or_short_bad (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (bs : List Bool) (hb : true ∈ bs) (els : List R) (hd : Dist els) (t : Nat) :
    ∃ F, sumS (fun τ => bv (!anyR (k + 1) bs (vecsT K k (e + 1) bs.length τ))) (tupL (prodL els els) t) = F ^ t ∧
      F + els.length ≤ bs.length * els.length + els.length * (k + 1) ^ e := by
  refine ⟨sumS (fun pr => bv (failB K k (e + 1) bs pr.1 pr.2)) (prodL els els), ?_, ?_⟩
  · rw [sumS_congr (fun τ => congrArg bv (anyR_short K k (e + 1) bs τ))]
    exact cnt_tup (prodL els els) (fun pr => failB K k (e + 1) bs pr.1 pr.2) t
  · rw [sum_prod (fun x y => failB K k (e + 1) bs x y)]
    exact short_fail K k hp hc hK h10 k' hk e hF bs hb els hd

end

end LibAccFqOr

#print axioms LibAccFqOr.anyR_short
#print axioms LibAccFqOr.or_short_bad
