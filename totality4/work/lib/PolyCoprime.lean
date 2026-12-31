/-
  lib/PolyCoprime.lean — T46 shared library, cycle 141: polynomial coprimality certificate (no common root).

    trim l               remove trailing 0 coefficients (when equality is decidable)
    ev_trim              ev (trim l) = ev l
    bezB u p v q         trim (u p + v q) = [1] as a Bool (coefficient lists)
    no_common_root       bezB = true, 1 ≠ 0 ⇒ if p(x) = 0 then q(x) ≠ 0
  (Computational check for agent1 LANGLANDS "irreducible cubic ⇒ field" and separability (gcd(f, f′) = 1 ⇒ distinct roots).)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyDiv
import lib.EulerCrit

namespace LibPolyCop
open DetChain LibRing LibPoly

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Remove trailing 0s (from the end). -/
def trim : List R → List R
  | [] => []
  | c :: l => match trim l with
    | [] => cond (decide (c = K.zero)) [] [c]
    | t :: ts => c :: t :: ts

theorem ev_trim (x : R) : ∀ l : List R, ev K (trim K l) x = ev K l x
  | [] => rfl
  | c :: l => by
    have ih := ev_trim x l
    unfold trim
    cases ht : trim K l with
    | nil =>
      rw [ht] at ih
      show ev K (cond (decide (c = K.zero)) [] [c]) x = K.add c (K.mul x (ev K l x))
      rw [← ih]
      cases hc : decide (c = K.zero)
      · show K.add c (K.mul x K.zero) = K.add c (K.mul x K.zero); rfl
      · have e : c = K.zero := of_decide_eq_true hc
        show K.zero = K.add c (K.mul x K.zero); rw [e]; show K.zero = K.add K.zero (K.mul x (ev K [] x)); show K.zero = K.add K.zero (K.mul x K.zero); lib_ring
    | cons t ts =>
      rw [ht] at ih
      show K.add c (K.mul x (ev K (t :: ts) x)) = K.add c (K.mul x (ev K l x))
      rw [ih]

def listEqB : List R → List R → Bool
  | [], [] => true
  | a :: l, b :: m => cond (decide (a = b)) (listEqB l m) false
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem listEqB_spec : ∀ {l m : List R}, listEqB l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: m, h => by
    unfold listEqB at h
    cases hab : decide (a = b)
    · rw [hab] at h; exact Bool.noConfusion h
    · rw [hab] at h; rw [of_decide_eq_true hab, listEqB_spec h]

def bezB (u p v q : List R) : Bool := listEqB (trim K (addP K (mulP K u p) (mulP K v q))) [K.one]

/-- **No common root.** -/
theorem no_common_root (u p v q : List R) (h : bezB K u p v q = true) (h10 : K.one ≠ K.zero)
    (x : R) (hp : ev K p x = K.zero) : ev K q x ≠ K.zero := by
  intro hq
  have e := listEqB_spec h
  have ev1 : ev K (trim K (addP K (mulP K u p) (mulP K v q))) x = ev K [K.one] x := congrArg (fun l => ev K l x) e
  rw [ev_trim, ev_addP, ev_mulP, ev_mulP, hp, hq] at ev1
  apply h10
  rw [show ev K [K.one] x = K.one by show K.add K.one (K.mul x K.zero) = K.one; lib_ring] at ev1
  rw [← ev1]; lib_ring

end LibPolyCop

section test
open LibMod
instance polyCopDecZN4 : DecidableEq (ZN 4) := LibEulerCrit.decZN 4
/-- 𝔽₅: 3·(x² + 1) + 2(x + 1)·(x − 1) = 1, so x² + 1 and x − 1 have no common root. -/
example : LibPolyCop.bezB (znR 4) [mk 4 3] [mk 4 1, mk 4 0, mk 4 1] [mk 4 2, mk 4 2] [mk 4 4, mk 4 1] = true := by decide
end test

#print axioms LibPolyCop.ev_trim
#print axioms LibPolyCop.no_common_root

#print axioms LibPolyCop.listEqB_spec
