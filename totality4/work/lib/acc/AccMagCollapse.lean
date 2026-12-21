/-
  lib/acc/AccMagCollapse.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, step "NP ⊆ ACC0 ⇒ Σ3SAT has
  ACC0 formulas of size poly(ℓ)" used by MMW19 Theorem 1.1 / Section 5: "if NP ⊂ C then the entire polynomial
  hierarchy collapses to C"). The hierarchy over a base class InP by bounded existential quantifiers, decided by
  finite search (no excluded middle):
    exQ p R x      some y of length p |x| has R (x ++ y) = true   (anyB over allBits)
    Sig k L        Sig 0 = InP; Sig (k + 1) L: L = exQ p R with Sig k (not R)  (R a Pi_k predicate)
    collapse       for a class Cls closed under pointwise equality and complement, if NP ⊆ Cls
                   (hNP: InP R → Cls (exQ p R)) and Cls is closed under one existential step (hext: Cls R → Cls (exQ p R)),
                   then Sig k ⊆ Cls for every k ≥ 1; in particular Sig 3 ⊆ Cls (sig3_in)
  hext is the non-uniform step of the source (hard-wire the circuit description as advice into an NP verifier, then
  fix the advice); for C = ACC0 (InAcc) it is the statement still to be matched with window 5's machine model.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRestrict

namespace LibAccMagCollapse
open LibAccRestrict

abbrev Lang := List Bool → Bool

def exQ (p : Nat → Nat) (R : Lang) : Lang := fun x => anyB (fun y => R (x ++ y)) (allBits (p x.length))

def notL (R : Lang) : Lang := fun x => !R x

/-- the hierarchy: Sig 0 = InP; Sig (k + 1) = existential over a Pi_k predicate. -/
def Sig (InP : Lang → Prop) : Nat → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ∃ p : Nat → Nat, ∃ R : Lang, Sig InP k (notL R) ∧ ∀ x, L x = exQ p R x

theorem not_not (b : Bool) : (!(!b)) = b := by cases b <;> rfl

theorem exQ_congr (p : Nat → Nat) (R R' : Lang) (h : ∀ x, R x = R' x) : ∀ x, exQ p R x = exQ p R' x := fun x => by
  show anyB (fun y => R (x ++ y)) (allBits (p x.length)) = anyB (fun y => R' (x ++ y)) (allBits (p x.length))
  generalize allBits (p x.length) = ys
  induction ys with
  | nil => rfl
  | cons y ys ih => show (R (x ++ y) || anyB _ ys) = (R' (x ++ y) || anyB _ ys); rw [h (x ++ y), ih]

theorem cls_of_notL (Cls : Lang → Prop) (hext' : ∀ L L', (∀ x, L x = L' x) → Cls L → Cls L')
    (hneg : ∀ L, Cls L → Cls (notL L)) (R : Lang) (h : Cls (notL R)) : Cls R :=
  hext' _ R (fun x => not_not (R x)) (hneg _ h)

/-- **Collapse: NP ⊆ Cls and one existential step give every level k ≥ 1.** -/
theorem collapse (InP Cls : Lang → Prop)
    (hPext : ∀ L L', (∀ x, L x = L' x) → InP L → InP L')
    (hPneg : ∀ L, InP L → InP (notL L))
    (hext' : ∀ L L', (∀ x, L x = L' x) → Cls L → Cls L')
    (hneg : ∀ L, Cls L → Cls (notL L))
    (hNP : ∀ p R, InP R → Cls (exQ p R))
    (hext : ∀ p R, Cls R → Cls (exQ p R)) :
    ∀ k L, Sig InP (k + 1) L → Cls L
  | 0, L, ⟨p, R, hR, hL⟩ =>
    have hP : InP R := hPext _ R (fun x => not_not (R x)) (hPneg _ hR)
    hext' _ L (fun x => (hL x).symm) (hNP p R hP)
  | k + 1, L, ⟨p, R, hR, hL⟩ =>
    have hC : Cls R := cls_of_notL Cls hext' hneg R (collapse InP Cls hPext hPneg hext' hneg hNP hext k (notL R) hR)
    hext' _ L (fun x => (hL x).symm) (hext p R hC)

/-- **Sigma_3 inside Cls.** -/
theorem sig3_in (InP Cls : Lang → Prop)
    (hPext : ∀ L L', (∀ x, L x = L' x) → InP L → InP L')
    (hPneg : ∀ L, InP L → InP (notL L))
    (hext' : ∀ L L', (∀ x, L x = L' x) → Cls L → Cls L')
    (hneg : ∀ L, Cls L → Cls (notL L))
    (hNP : ∀ p R, InP R → Cls (exQ p R))
    (hext : ∀ p R, Cls R → Cls (exQ p R)) (L : Lang) (h : Sig InP 3 L) : Cls L :=
  collapse InP Cls hPext hPneg hext' hneg hNP hext 2 L h

end LibAccMagCollapse

#print axioms LibAccMagCollapse.not_not
#print axioms LibAccMagCollapse.exQ_congr
#print axioms LibAccMagCollapse.cls_of_notL
#print axioms LibAccMagCollapse.collapse
#print axioms LibAccMagCollapse.sig3_in
