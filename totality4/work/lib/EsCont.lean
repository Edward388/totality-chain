/-
  lib/EsCont.lean — T46 shared library: the exponential terms and partial sums are continuous in x
  (ordered field, 1 ≠ 0, ε-δ continuity on kSp).
    ed_id                   x ↦ x is continuous
    et_ed                   x ↦ x^k/k! is continuous
    es_ed                   x ↦ Σ_{k<n} x^k/k! is continuous
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ContAlg
import lib.ExpCauchy

namespace LibEsCont
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibContAlg LibExpCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem ed_id : CtsED K P (kSp K P) (kSp K P) (fun x => x) := fun _ e he => ⟨e, he, fun _ h => h⟩

include h10 in
theorem et_ed : ∀ k, CtsED K P (kSp K P) (kSp K P) (fun x => et K P F x k)
  | 0 => ed_const K P (kSp K P) K.one
  | k + 1 => ed_mul K P F h10 (kSp K P) _ _ (ed_mul K P F h10 (kSp K P) _ _ (et_ed k) (ed_id K P))
      (ed_const K P (kSp K P) (F.inv (castN K (k + 1))))

include h10 in
/-- **Each partial sum of the exponential series is continuous.** -/
theorem es_ed : ∀ n, CtsED K P (kSp K P) (kSp K P) (fun x => es K P F x n)
  | 0 => ed_const K P (kSp K P) K.zero
  | n + 1 => ed_add K P F (kSp K P) _ _ (es_ed n) (et_ed K P F h10 n)

end LibEsCont

#print axioms LibEsCont.ed_id
#print axioms LibEsCont.et_ed
#print axioms LibEsCont.es_ed
