/-
  lib/acc/AccEwAF2.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2: the Razborov–Smolensky approximation
  of a window 5 formula f (found/Pnp815, MOD gates of modulus 2) as an F_2 function of the input bits y, for one shared
  list τ of t rounds (masks). OR gates become t random parities, AND gates ¬OR¬, MOD 2 gates exact parities.
    asgB y                 the assignment i ↦ y_i of the input word y
    apA τ f, apL τ l       the approximation
    badA τ y f             some OR/AND gate of f fails at y (its true child values are nonzero and every round of τ
                           has even parity on them)
    any_or, all_or         anyA = orL of the values, allA = ¬ orL of the negated values
    ap_ok                  ModP2 f, badA τ y f = false ⇒ apA τ f y = evA (asgB y) f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAF1

namespace LibAccEwAF2
open Found.Pnp815 LibAccFqRounds LibAccEwSplit LibAccEwHit LibAccEwDegOps LibAccEwParity LibAccEwOrT LibAccEwAF1

def asgB (y : List Bool) : Nat → Bool := fun i => projB i y

def notL : List (List Bool → Bool) → List (List Bool → Bool)
  | [] => []
  | g :: gs => notF g :: notL gs

def negV : List Bool → List Bool
  | [] => []
  | b :: v => (!b) :: negV v

mutual
def apA (τ : List (List Bool)) : AF → (List Bool → Bool)
  | .var i => projB i
  | .neg f => notF (apA τ f)
  | .andG l => notF (orRF τ (notL (apL τ l)))
  | .orG l => orRF τ (apL τ l)
  | .modG _ l => fun y => xorV (vals (apL τ l) y)
def apL (τ : List (List Bool)) : AFL → List (List Bool → Bool)
  | .nil => []
  | .cons f l => apA τ f :: apL τ l
end

/-- a gate fails: true values nonzero and every round even. -/
def gfail (τ : List (List Bool)) (v : List Bool) : Bool := orL v && failR v τ

mutual
def badA (τ : List (List Bool)) (y : List Bool) : AF → Bool
  | .var _ => false
  | .neg f => badA τ y f
  | .andG l => badL τ y l || gfail τ (negV (valsL (asgB y) l))
  | .orG l => badL τ y l || gfail τ (valsL (asgB y) l)
  | .modG _ l => badL τ y l
def badL (τ : List (List Bool)) (y : List Bool) : AFL → Bool
  | .nil => false
  | .cons f l => badA τ y f || badL τ y l
end

theorem any_or (x : Nat → Bool) : ∀ l : AFL, anyA x l = orL (valsL x l)
  | .nil => rfl
  | .cons f l => by show (evA x f || anyA x l) = (evA x f || orL (valsL x l)); rw [any_or x l]

theorem all_or (x : Nat → Bool) : ∀ l : AFL, allA x l = !orL (negV (valsL x l))
  | .nil => rfl
  | .cons f l => by
    show (evA x f && allA x l) = !((!evA x f) || orL (negV (valsL x l)))
    rw [all_or x l]; cases evA x f <;> rfl

theorem vals_not (y : List Bool) : ∀ gs : List (List Bool → Bool), vals (notL gs) y = negV (vals gs y)
  | [] => rfl
  | g :: gs => by show (!g y) :: vals (notL gs) y = (!g y) :: negV (vals gs y); rw [vals_not y gs]

theorem all_not_any (g : List Bool → Bool) : ∀ τ : List (List Bool), allB (fun a => !g a) τ = !anyB g τ
  | [] => rfl
  | a :: τ => by
    show ((!g a) && allB (fun a => !g a) τ) = !(g a || anyB g τ)
    rw [all_not_any g τ]; cases g a <;> rfl

/-- the t-round OR is right unless the gate fails. -/
theorem or_right (τ : List (List Bool)) (v : List Bool) (h : gfail τ v = false) :
    anyB (fun a => dotB a v) τ = orL v := by
  cases ho : orL v with
  | false => exact or_ok_zero v ho τ
  | true =>
    have h' : (orL v && failR v τ) = false := h
    rw [ho] at h'
    have e : failR v τ = !anyB (fun a => dotB a v) τ := all_not_any (fun a => dotB a v) τ
    rw [e] at h'
    revert h'; cases anyB (fun a => dotB a v) τ <;> intro h'
    · exact Bool.noConfusion h'
    · rfl

theorem or_false_l {a b : Bool} (h : (a || b) = false) : a = false := by cases a; rfl; exact Bool.noConfusion h
theorem or_false_r {a b : Bool} (h : (a || b) = false) : b = false := by cases a; exact h; exact Bool.noConfusion h

mutual
/-- **The approximation is right where no gate fails.** -/
theorem ap_ok (τ : List (List Bool)) (y : List Bool) : ∀ f : AF, ModP2 f → badA τ y f = false →
    apA τ f y = evA (asgB y) f
  | .var _, _, _ => rfl
  | .neg f, hm, hb => by
    show (!apA τ f y) = !evA (asgB y) f
    rw [ap_ok τ y f hm hb]
  | .andG l, hm, hb => by
    have hb' : (badL τ y l || gfail τ (negV (valsL (asgB y) l))) = false := hb
    have hv := apL_ok τ y l hm (or_false_l hb')
    show (!anyB (fun a => dotB a (vals (notL (apL τ l)) y)) τ) = allA (asgB y) l
    rw [vals_not, hv, or_right τ _ (or_false_r hb'), all_or]
  | .orG l, hm, hb => by
    have hb' : (badL τ y l || gfail τ (valsL (asgB y) l)) = false := hb
    have hv := apL_ok τ y l hm (or_false_l hb')
    show anyB (fun a => dotB a (vals (apL τ l) y)) τ = anyA (asgB y) l
    rw [hv, or_right τ _ (or_false_r hb'), any_or]
  | .modG m l, ⟨hm2, hm⟩, hb => by
    subst hm2
    have hv := apL_ok τ y l hm hb
    show xorV (vals (apL τ l) y) = evA (asgB y) (.modG 2 l)
    rw [hv, ev_mod2]
theorem apL_ok (τ : List (List Bool)) (y : List Bool) : ∀ l : AFL, ModP2L l → badL τ y l = false →
    vals (apL τ l) y = valsL (asgB y) l
  | .nil, _, _ => rfl
  | .cons f l, ⟨hf, hl⟩, hb => by
    show apA τ f y :: vals (apL τ l) y = evA (asgB y) f :: valsL (asgB y) l
    rw [ap_ok τ y f hf (or_false_l hb), apL_ok τ y l hl (or_false_r hb)]
end

end LibAccEwAF2

#print axioms LibAccEwAF2.any_or
#print axioms LibAccEwAF2.all_or
#print axioms LibAccEwAF2.vals_not
#print axioms LibAccEwAF2.all_not_any
#print axioms LibAccEwAF2.or_right
#print axioms LibAccEwAF2.or_false_l
#print axioms LibAccEwAF2.or_false_r
#print axioms LibAccEwAF2.ap_ok
#print axioms LibAccEwAF2.apL_ok
