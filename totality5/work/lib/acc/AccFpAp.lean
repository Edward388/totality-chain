/-
  lib/acc/AccFpAp.lean — T46 shared library, P vs NP cell 5' (round 254, route (ii) for a general prime p): the
  approximation of a whole AF formula whose MOD gates all have modulus P (ModPp P), the p-analogue of AccF3Ap. For a
  seed τ, apAp P τ f replaces each OR by the approximation orRp P τ (AccFpOr), each AND by its De Morgan dual, and keeps
  each MOD P gate exact (nzN of the count modulo P). badAp P τ y f marks the inputs where some OR/AND gate fails; where
  no gate fails the approximation equals the formula (ap_ok, with asgB y as the assignment).
    ModPp, ModPpL, dotB_false, orRp_sound, apAp, apLp, gfailp, badAp, badLp, orp_right, nT_valsL, ap_ok, apL_ok
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpGates
import lib.acc.AccF3Ap

namespace LibAccFpAp
open Found.Pnp815 LibMod LibAccRSCount LibAccF3Deg LibAccEwOrT LibAccEwDegOps LibAccEwAF1 LibAccEwAF2 LibAccMod9
  LibAccFpGate LibAccFpOr LibAccFpGates

mutual
def ModPp (P : Nat) : AF → Prop
  | .var _ => True
  | .neg f => ModPp P f
  | .andG l => ModPpL P l
  | .orG l => ModPpL P l
  | .modG m l => m = P ∧ ModPpL P l
def ModPpL (P : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => ModPp P f ∧ ModPpL P l
end

theorem dotB_false : ∀ (v : List Bool) (a : List Nat), LibAccEwParity.orL v = false → dotB v a = 0
  | [], _, _ => rfl
  | b :: v, a, h => by
    have h' : (b || LibAccEwParity.orL v) = false := h
    cases b with
    | true => exact Bool.noConfusion h'
    | false =>
      show cond false (hd a) 0 + dotB v (tl a) = 0
      rw [dotB_false v (tl a) h']; rfl

theorem orRp_sound (P : Nat) (hP : 0 < P) (v : List Bool) (h : LibAccEwParity.orL v = false) :
    ∀ τ, orRp P τ v = false
  | [] => rfl
  | a :: τ => by
    show (nzN (md P (dotB v a)) || orRp P τ v) = false
    rw [dotB_false v a h, orRp_sound P hP v h τ, md_of_lt hP hP]; rfl

mutual
def apAp (P : Nat) (τ : List (List Nat)) : AF → (List Bool → Bool)
  | .var i => projB i
  | .neg f => fun y => !(apAp P τ f y)
  | .andG l => fun y => !(orRp P τ (negV (vals (apLp P τ l) y)))
  | .orG l => fun y => orRp P τ (vals (apLp P τ l) y)
  | .modG _ l => fun y => nzN (md P (nT (vals (apLp P τ l) y)))
def apLp (P : Nat) (τ : List (List Nat)) : AFL → List (List Bool → Bool)
  | .nil => []
  | .cons f l => apAp P τ f :: apLp P τ l
end

def gfailp (P : Nat) (τ : List (List Nat)) (v : List Bool) : Bool := LibAccEwParity.orL v && !(orRp P τ v)

mutual
def badAp (P : Nat) (τ : List (List Nat)) (y : List Bool) : AF → Bool
  | .var _ => false
  | .neg f => badAp P τ y f
  | .andG l => badLp P τ y l || gfailp P τ (negV (valsL (asgB y) l))
  | .orG l => badLp P τ y l || gfailp P τ (valsL (asgB y) l)
  | .modG _ l => badLp P τ y l
def badLp (P : Nat) (τ : List (List Nat)) (y : List Bool) : AFL → Bool
  | .nil => false
  | .cons f l => badAp P τ y f || badLp P τ y l
end

theorem orp_right (P : Nat) (hP : 0 < P) (τ : List (List Nat)) (v : List Bool) (h : gfailp P τ v = false) :
    orRp P τ v = LibAccEwParity.orL v := by
  cases ho : LibAccEwParity.orL v with
  | false => exact orRp_sound P hP v ho τ
  | true =>
    have h' : (LibAccEwParity.orL v && !(orRp P τ v)) = false := h
    rw [ho] at h'
    revert h'; cases orRp P τ v <;> intro h'
    · exact Bool.noConfusion h'
    · rfl

theorem nT_valsL (x : Nat → Bool) : ∀ l : AFL, nT (valsL x l) = cntN x l
  | .nil => rfl
  | .cons f l => by
    show b2n (evA x f) + nT (valsL x l) = (match evA x f with | true => cntN x l + 1 | false => cntN x l)
    rw [nT_valsL x l]
    cases evA x f
    · exact Nat.zero_add _
    · exact Nat.add_comm _ _

mutual
/-- **The approximation is right where no gate fails.** -/
theorem ap_ok (P : Nat) (hP : 0 < P) (τ : List (List Nat)) (y : List Bool) : ∀ f : AF, ModPp P f → badAp P τ y f = false →
    apAp P τ f y = evA (asgB y) f
  | .var _, _, _ => rfl
  | .neg f, hm, hb => by
    show (!apAp P τ f y) = !evA (asgB y) f
    rw [ap_ok P hP τ y f hm hb]
  | .andG l, hm, hb => by
    have hb' : (badLp P τ y l || gfailp P τ (negV (valsL (asgB y) l))) = false := hb
    have hv := apL_ok P hP τ y l hm (or_false_l hb')
    show (!orRp P τ (negV (vals (apLp P τ l) y))) = allA (asgB y) l
    rw [hv, orp_right P hP τ _ (or_false_r hb'), all_or]
  | .orG l, hm, hb => by
    have hb' : (badLp P τ y l || gfailp P τ (valsL (asgB y) l)) = false := hb
    have hv := apL_ok P hP τ y l hm (or_false_l hb')
    show orRp P τ (vals (apLp P τ l) y) = anyA (asgB y) l
    rw [hv, orp_right P hP τ _ (or_false_r hb'), any_or]
  | .modG m l, ⟨hmP, hm⟩, hb => by
    subst hmP
    have hv := apL_ok m hP τ y l hm hb
    show nzN (md m (nT (vals (apLp m τ l) y))) = nzN (cntM (asgB y) m l)
    rw [hv, nT_valsL, cntM_md _ m hP]
theorem apL_ok (P : Nat) (hP : 0 < P) (τ : List (List Nat)) (y : List Bool) : ∀ l : AFL, ModPpL P l → badLp P τ y l = false →
    vals (apLp P τ l) y = valsL (asgB y) l
  | .nil, _, _ => rfl
  | .cons f l, ⟨hf, hl⟩, hb => by
    show apAp P τ f y :: vals (apLp P τ l) y = evA (asgB y) f :: valsL (asgB y) l
    rw [ap_ok P hP τ y f hf (or_false_l hb), apL_ok P hP τ y l hl (or_false_r hb)]
end

end LibAccFpAp

#print axioms LibAccFpAp.dotB_false
#print axioms LibAccFpAp.orRp_sound
#print axioms LibAccFpAp.orp_right
#print axioms LibAccFpAp.nT_valsL
#print axioms LibAccFpAp.ap_ok
#print axioms LibAccFpAp.apL_ok
