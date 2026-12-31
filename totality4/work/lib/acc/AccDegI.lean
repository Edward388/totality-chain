/-
  lib/acc/AccDegI.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C2)–(C3)): degree bounds (number
  of gates in a mask) for gate-variable polynomials, through the operations used by the gate polynomials and the
  folding step: an explicit Nat bound function for each layer, as agreed with window 5 (the closed forms are window 5's).
    len_app        (ms ++ ns).length = ms.length + ns.length   (by hand; core's lemma pulls propext)
    degLe_mono, degLe_app, degLe_scI, degLe_mulC, degLe_mulI     masks add their lengths under products
    degLe_amp1     degLe E q → degLe (3E) (amp1 q);   degLe_ampI: degLe (3^j E) (ampI j q)
    degLe_prodI    every Q i of degree ≤ E → degLe (|ms| E) (prodI Q ms)
    degLe_substI   degLe D r, every Q i of degree ≤ E → degLe (D E) (substI Q r)
    degLe_foldI    the folded polynomial has degree ≤ D · 3^j · E
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFoldI

namespace LibAccDegI
open LibInt LibAccEvalI LibAccGateI LibAccSubstI LibAccFoldI

theorem len_app : ∀ ms ns : List Nat, (ms ++ ns).length = ms.length + ns.length
  | [], ns => (Nat.zero_add _).symm
  | _ :: ms, ns => by
    show (ms ++ ns).length + 1 = ms.length + 1 + ns.length
    rw [len_app ms ns]; generalize ms.length = a; generalize ns.length = b; lib_nat

theorem degLe_mono {D D' : Nat} (h : D ≤ D') : ∀ r : PolI, degLe D r → degLe D' r
  | [], _ => trivial
  | _ :: r, ⟨hm, hr⟩ => ⟨Nat.le_trans hm h, degLe_mono h r hr⟩

theorem degLe_app {D : Nat} : ∀ r s : PolI, degLe D r → degLe D s → degLe D (r ++ s)
  | [], _, _, hs => hs
  | _ :: r, s, ⟨hm, hr⟩, hs => ⟨hm, degLe_app r s hr hs⟩

theorem degLe_scI {D : Nat} (a : Int) : ∀ r : PolI, degLe D r → degLe D (scI a r)
  | [], _ => trivial
  | _ :: r, ⟨hm, hr⟩ => ⟨hm, degLe_scI a r hr⟩

theorem degLe_mulC {D1 D2 : Nat} (c : Int) (ms : List Nat) (hms : ms.length ≤ D1) :
    ∀ s : PolI, degLe D2 s → degLe (D1 + D2) (mulC c ms s)
  | [], _ => trivial
  | (_, ns) :: s, ⟨hn, hs⟩ => ⟨by rw [len_app]; exact Nat.add_le_add hms hn, degLe_mulC c ms hms s hs⟩

theorem degLe_mulI {D1 D2 : Nat} : ∀ r s : PolI, degLe D1 r → degLe D2 s → degLe (D1 + D2) (mulI r s)
  | [], _, _, _ => trivial
  | (c, ms) :: r, s, ⟨hm, hr⟩, hs => degLe_app _ _ (degLe_mulC c ms hm s hs) (degLe_mulI r s hr hs)

theorem degLe_constI (c : Int) : degLe 0 (constI c) := ⟨Nat.le_refl 0, trivial⟩

theorem degLe_amp1 {E : Nat} (q : PolI) (hq : degLe E q) : degLe (3 * E) (amp1 q) := by
  have e3 : E + E + E = 3 * E := by lib_nat
  have h2 : degLe (3 * E) (mulI q q) :=
    degLe_mono (by rw [← e3]; exact Nat.le_add_right _ _) _ (degLe_mulI q q hq hq)
  have h3 : degLe (3 * E) (mulI (mulI q q) q) := by
    rw [← e3]; exact degLe_mulI _ q (degLe_mulI q q hq hq) hq
  exact degLe_app _ _ (degLe_scI 3 _ h2) (degLe_scI (-2) _ h3)

theorem degLe_ampI {E : Nat} : ∀ (j : Nat) (q : PolI), degLe E q → degLe (3 ^ j * E) (ampI j q)
  | 0, q, hq => by rw [show 3 ^ 0 * E = E by show 1 * E = E; exact Nat.one_mul E]; exact hq
  | j + 1, q, hq => by
    have e : 3 * (3 ^ j * E) = 3 ^ (j + 1) * E := by
      show 3 * (3 ^ j * E) = 3 ^ j * 3 * E; generalize 3 ^ j = P; lib_nat
    rw [← e]; exact degLe_amp1 _ (degLe_ampI j q hq)

theorem degLe_prodI {E : Nat} (Q : Nat → PolI) (hQ : ∀ i, degLe E (Q i)) :
    ∀ ms : List Nat, degLe (ms.length * E) (prodI Q ms)
  | [] => by rw [show [].length * E = 0 from Nat.zero_mul E]; exact degLe_constI 1
  | i :: ms => by
    have e : E + ms.length * E = (ms.length + 1) * E := by generalize ms.length = a; lib_nat
    show degLe ((ms.length + 1) * E) (mulI (Q i) (prodI Q ms))
    rw [← e]; exact degLe_mulI _ _ (hQ i) (degLe_prodI Q hQ ms)

/-- **Degree of a substitution.** -/
theorem degLe_substI {D E : Nat} (Q : Nat → PolI) (hQ : ∀ i, degLe E (Q i)) :
    ∀ r : PolI, degLe D r → degLe (D * E) (substI Q r)
  | [], _ => trivial
  | (c, ms) :: r, ⟨hm, hr⟩ =>
    degLe_app _ _ (degLe_scI c _ (degLe_mono (Nat.mul_le_mul_right E hm) _ (degLe_prodI Q hQ ms)))
      (degLe_substI Q hQ r hr)

/-- **Degree of the folded polynomial.** -/
theorem degLe_foldI {D E : Nat} (j : Nat) (Q : Nat → PolI) (hQ : ∀ i, degLe E (Q i)) (r : PolI) (hr : degLe D r) :
    degLe (D * (3 ^ j * E)) (substI (fun i => ampI j (Q i)) r) :=
  degLe_substI (fun i => ampI j (Q i)) (fun i => degLe_ampI j (Q i) (hQ i)) r hr

end LibAccDegI

#print axioms LibAccDegI.len_app
#print axioms LibAccDegI.degLe_mono
#print axioms LibAccDegI.degLe_mulI
#print axioms LibAccDegI.degLe_amp1
#print axioms LibAccDegI.degLe_ampI
#print axioms LibAccDegI.degLe_prodI
#print axioms LibAccDegI.degLe_substI
#print axioms LibAccDegI.degLe_foldI

#print axioms LibAccDegI.degLe_app
#print axioms LibAccDegI.degLe_scI
#print axioms LibAccDegI.degLe_mulC
#print axioms LibAccDegI.degLe_constI
