/-
  lang/FibreCount — T51 / G4 (b1) at all n, (pp2) step (h4)(ii) count: **a nonzero linear condition mod p has p
  solutions in [0, p)²**: for p = j + 2 prime and (u, v) ≢ (0, 0) (mod p),
    term_eq      [p | T + su + tv] = δ(s'u' + t'v', −T')   in ℤ/p   (lang/IndGlue)
    fibre_count  #{(s, t) ∈ [0, p)² : p | T + su + tv} = p          (lang/LinCountAll, lang/RangeSplit.allZ_rg)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.LinCountAll
import lang.RangeSplit
import lang.IndGlue
import lang.TwoPower

namespace FibreCount

open FTAChain DetChain YMChain FiniteRecChain ZMod CMInert

local notation "Z" => LibInt.intR

def ind (j x : Nat) : Int := if md j x = 0 then 1 else 0

theorem mk_lin (j u v : Nat) (z w : Zp j) :
    mk j (z.val * u + w.val * v) = (ring j).add ((ring j).mul z (mk j u)) ((ring j).mul w (mk j v)) := by
  rw [← PrimeOneModQ.mk_add, ← TwoPower.mk_mul, ← TwoPower.mk_mul, mk_val, mk_val]

theorem term_eq (j T u v : Nat) (z w : Zp j) :
    ind j (T + (z.val * u + w.val * v))
      = delta Z ((ring j).add ((ring j).mul z (mk j u)) ((ring j).mul w (mk j v))) ((ring j).neg (mk j T)) := by
  rw [← mk_lin]
  unfold ind
  by_cases h : md j (T + (z.val * u + w.val * v)) = 0
  · rw [ite_pos' _ _ h, LinCountAll.dpos ((IndGlue.glue j T _).1 h)]
    rfl
  · rw [ite_neg' _ _ h, LinCountAll.dneg (fun e => h ((IndGlue.glue j T _).2 e))]
    rfl

theorem fibre_count (j T u v : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hnz : ¬ (md (j + 1) u = 0 ∧ md (j + 1) v = 0)) :
    sumK Z (fun s => sumK Z (fun t => ind (j + 1) (T + (s * u + t * v))) (RangeSplit.rg (j + 1 + 1)))
      (RangeSplit.rg (j + 1 + 1)) = Int.ofNat (j + 1 + 1) := by
  rw [← RangeSplit.allZ_rg (j + 1) _ (j + 1 + 1) (Nat.le_refl _)]
  rw [sumK_ext Z _ (fun z : Zp (j + 1) => sumK Z (fun w : Zp (j + 1) =>
        delta Z ((ring (j + 1)).add ((ring (j + 1)).mul z (mk (j + 1) u)) ((ring (j + 1)).mul w (mk (j + 1) v)))
          ((ring (j + 1)).neg (mk (j + 1) T))) (allZ (j + 1) (j + 1 + 1)))
      (fun z => by
        rw [← RangeSplit.allZ_rg (j + 1) _ (j + 1 + 1) (Nat.le_refl _)]
        exact sumK_ext Z _ _ (fun w => term_eq (j + 1) T u v z w) _)]
  by_cases hv : md (j + 1) v = 0
  · have hu : mk (j + 1) u ≠ (ring (j + 1)).zero := fun e => hnz ⟨congrArg Subtype.val e, hv⟩
    exact LinCountAll.lin_count_u j hpr _ _ _ hu
  · have hv' : mk (j + 1) v ≠ (ring (j + 1)).zero := fun e => hv (congrArg Subtype.val e)
    exact LinCountAll.lin_count j hpr _ _ _ hv'

end FibreCount

#print axioms FibreCount.mk_lin
#print axioms FibreCount.term_eq
#print axioms FibreCount.fibre_count
