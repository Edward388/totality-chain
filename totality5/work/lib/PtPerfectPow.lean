/-
  lib/PtPerfectPow.lean — T46 shared library: over a perfect ring of characteristic p (every element has a p-th
  root, given by rt : R → R) without zero divisors (1 ≠ 0), a polynomial with zero derivative is a p-th power.
    fr_cf_map_rt     (rt a)^p = a coefficientwise
    pow_of_comp      f = g(x^p) ⇒ f = h^p, h = rt g (coefficientwise)
    perfect_pow      f' = 0 ⇒ ∃ h, f = h^p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDerKer

namespace LibPtPerfectPow
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyCRing LibPolyEv LibPtComp LibPtMap LibPtFrob LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (rt : R → R) (hrt : ∀ a, pw K (rt a) (k + 1) = a)

omit [DecidableEq R] in
include hrt in
theorem fr_cf_map_rt : ∀ (l : List R) (j : Nat), fr K k (cf K (l.map rt) j) = cf K l j
  | [], _ => fr_zero K k
  | a :: _, 0 => hrt a
  | _ :: l, j + 1 => fr_cf_map_rt l j

variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hrt hp hc in
/-- f = g(x^p) ⇒ f = h^p with h the coefficientwise p-th root of g. -/
theorem pow_of_comp (g : Pt K) :
    compT K (pw (polyR K) (Xp K) (k + 1)) g = pw (polyR K) (emb K (g.1.map rt)) (k + 1) := by
  rw [frobT K k hp hc (emb K (g.1.map rt))]
  have e : mapT K K (fr K k) (emb K (g.1.map rt)) = g := by
    show emb K ((emb K (g.1.map rt)).1.map (fr K k)) = g
    refine (emb_ext K _ g.1 (fun j => ?_)).trans (LibPtDomain.emb_self K g)
    rw [LibResMap.cf_map K K (fr K k) (fr_zero K k), val_emb]
    exact fr_cf_map_rt K k rt hrt g.1 j
  rw [e]

include hrt hp hc in
/-- **Perfect ring: f' = 0 ⇒ f is a p-th power.** -/
theorem perfect_pow (hK : NoZD K) (h10 : K.one ≠ K.zero) (f : Pt K) (h : derT K f = (polyR K).zero) :
    ∃ q : Pt K, f = pw (polyR K) q (k + 1) := by
  obtain ⟨g, hg⟩ := LibPtDerKer.derker_to K k hp hc hK h10 f h
  exact ⟨_, hg.trans (pow_of_comp K k rt hrt hp hc g)⟩

end LibPtPerfectPow

#print axioms LibPtPerfectPow.fr_cf_map_rt
#print axioms LibPtPerfectPow.pow_of_comp
#print axioms LibPtPerfectPow.perfect_pow
