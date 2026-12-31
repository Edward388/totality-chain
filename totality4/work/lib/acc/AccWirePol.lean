/-
  lib/acc/AccWirePol.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, statement S2 of window 5, corrected
  form, item (1)): wires with negation flags as gate-variable polynomials. A wire (i, false) is the variable i, a wire
  (i, true) is notI (variable i); at the 0/1 point of the layer below its value is exactly the 0/1 wire value. A gate
  polynomial P in the wire variables 0, 1, … is moved to the layer below by substituting the wire polynomials; the value
  is P at the 0/1 point of the wire values, the degree is unchanged and the norm grows at most by 2^D.
    wirePol, evalI_wirePol    wire polynomial and its exact value
    wireQ ws                  substitution j ↦ wirePol (j-th wire) (0 past the end)
    evalI_wireQ               evalI (substI (wireQ ws) P) at the layer below = evalI P at the wire values
    norm_wireQ, degLe_wireQ   norm ≤ norm P · 2^D, degree ≤ D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerC
import lib.acc.AccGateDeg
import lib.acc.AccGateNorm

namespace LibAccWirePol
open LibInt LibAccMultilin LibAccEvalI LibAccGateI LibAccSubstI LibAccDegI LibAccGateDeg LibAccGateNorm LibAccLayerC

/-- polynomial of a flagged wire. -/
def wirePol (w : Nat × Bool) : PolI :=
  match w.2 with
  | false => varI w.1
  | true => notI (varI w.1)

/-- the 0/1 point of a list of values. -/
def ptL (vals : List Bool) : Nat → Int := vB (nthB vals)

theorem evalI_notI (r : PolI) (v : Nat → Int) : evalI (notI r) v = 1 + -1 * evalI r v := by
  show evalI (constI 1 ++ scI (-1) r) v = _
  rw [evalI_app, evalI_constI, evalI_scI]

/-- **Exact value of a wire polynomial.** -/
theorem evalI_wirePol (vals : List Bool) (w : Nat × Bool) :
    evalI (wirePol w) (ptL vals) = Int.ofNat (bv (wireV vals w)) := by
  match w with
  | (i, false) =>
    show evalI (varI i) (ptL vals) = Int.ofNat (bv (nthB vals i))
    rw [evalI_varI]; rfl
  | (i, true) =>
    show evalI (notI (varI i)) (ptL vals) = Int.ofNat (bv (!(nthB vals i)))
    rw [evalI_notI, evalI_varI]
    show 1 + -1 * Int.ofNat (bv (nthB vals i)) = Int.ofNat (bv (!(nthB vals i)))
    cases nthB vals i <;> rfl

def nthW : List (Nat × Bool) → Nat → Option (Nat × Bool)
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: ws, j + 1 => nthW ws j

/-- substitution of the wire polynomials. -/
def wireQ (ws : List (Nat × Bool)) (j : Nat) : PolI :=
  match nthW ws j with
  | some w => wirePol w
  | none => []

theorem wireQ_pt (vals : List Bool) : ∀ (ws : List (Nat × Bool)) (j : Nat),
    evalI (wireQ ws j) (ptL vals) = ptL (wvals vals ws) j
  | [], _ => rfl
  | w :: _, 0 => evalI_wirePol vals w
  | _ :: ws, j + 1 => wireQ_pt vals ws j

theorem monI_ext {v w : Nat → Int} (h : ∀ i, v i = w i) : ∀ ms, monI v ms = monI w ms
  | [] => rfl
  | i :: ms => by show v i * monI v ms = w i * monI w ms; rw [h i, monI_ext h ms]

theorem evalI_ext {v w : Nat → Int} (h : ∀ i, v i = w i) : ∀ r : PolI, evalI r v = evalI r w
  | [] => rfl
  | (c, ms) :: r => by show c * monI v ms + evalI r v = c * monI w ms + evalI r w; rw [monI_ext h ms, evalI_ext h r]

/-- **A gate polynomial read through flagged wires.** -/
theorem evalI_wireQ (vals : List Bool) (ws : List (Nat × Bool)) (P : PolI) :
    evalI (substI (wireQ ws) P) (ptL vals) = evalI P (ptL (wvals vals ws)) := by
  rw [evalI_substI]; exact evalI_ext (wireQ_pt vals ws) P

theorem norm_wirePol (w : Nat × Bool) : norm (wirePol w) ≤ 2 := by
  match w with
  | (i, false) => exact Nat.le_succ 1
  | (i, true) =>
    show norm (notI (varI i)) ≤ 2
    rw [norm_notI]; exact Nat.le_refl 2

theorem norm_wireQ_i (ws : List (Nat × Bool)) (j : Nat) : norm (wireQ ws j) ≤ 2 := by
  unfold wireQ
  cases nthW ws j with
  | none => exact Nat.zero_le 2
  | some w => exact norm_wirePol w

theorem degLe_wirePol (w : Nat × Bool) : degLe 1 (wirePol w) := by
  match w with
  | (i, false) => exact degLe_varI i
  | (i, true) => exact degLe_notI (varI i) (degLe_varI i)

theorem degLe_wireQ_i (ws : List (Nat × Bool)) (j : Nat) : degLe 1 (wireQ ws j) := by
  unfold wireQ
  cases nthW ws j with
  | none => trivial
  | some w => exact degLe_wirePol w

/-- **Norm after reading through wires.** -/
theorem norm_wireQ (ws : List (Nat × Bool)) {D : Nat} (P : PolI) (h : degLe D P) :
    norm (substI (wireQ ws) P) ≤ norm P * 2 ^ D :=
  norm_substI_le (wireQ ws) (Nat.le_succ 1) (norm_wireQ_i ws) P h

/-- **Degree after reading through wires.** -/
theorem degLe_wireQ (ws : List (Nat × Bool)) {D : Nat} (P : PolI) (h : degLe D P) : degLe D (substI (wireQ ws) P) := by
  have h1 := degLe_substI (wireQ ws) (degLe_wireQ_i ws) P h
  rw [Nat.mul_one] at h1
  exact h1

end LibAccWirePol

#print axioms LibAccWirePol.evalI_notI
#print axioms LibAccWirePol.evalI_wirePol
#print axioms LibAccWirePol.wireQ_pt
#print axioms LibAccWirePol.evalI_ext
#print axioms LibAccWirePol.evalI_wireQ
#print axioms LibAccWirePol.norm_wirePol
#print axioms LibAccWirePol.degLe_wirePol
#print axioms LibAccWirePol.norm_wireQ
#print axioms LibAccWirePol.degLe_wireQ

#print axioms LibAccWirePol.monI_ext
#print axioms LibAccWirePol.norm_wireQ_i
#print axioms LibAccWirePol.degLe_wireQ_i
