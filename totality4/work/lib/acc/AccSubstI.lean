/-
  lib/acc/AccSubstI.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C2)–(C3)): substitution of
  gate-variable polynomials into a gate-variable polynomial (one layer of gates written in the gates of the layer
  below), with its value and its exact coefficient norm, for chaining folding steps through the layers.
    prodI Q ms     Π_{i ∈ ms} Q i            evalI_prodI, norm_prodI = Π norm (Q i)
    substI Q r     r with each gate i replaced by Q i
    evalI_substI   evalI (substI Q r) v = evalI r (fun i => evalI (Q i) v)
    norm_substI    norm (substI Q r) = Σ_{(c, ms) ∈ r} |c| · Π_{i ∈ ms} norm (Q i)
    norm_substI_le if norm (Q i) ≤ B for every i and every mask of r has at most D gates, then norm ≤ norm r · B^D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNormI

namespace LibAccSubstI
open LibInt LibAccEvalI LibAccGateI LibAccNormI

abbrev PolI := List (Int × List Nat)

def prodI (Q : Nat → PolI) : List Nat → PolI
  | [] => constI 1
  | i :: ms => mulI (Q i) (prodI Q ms)

def substI (Q : Nat → PolI) : PolI → PolI
  | [] => []
  | (c, ms) :: r => scI c (prodI Q ms) ++ substI Q r

theorem evalI_prodI (Q : Nat → PolI) (v : Nat → Int) :
    ∀ ms, evalI (prodI Q ms) v = monI (fun i => evalI (Q i) v) ms
  | [] => evalI_constI v 1
  | i :: ms => by
    show evalI (mulI (Q i) (prodI Q ms)) v = evalI (Q i) v * monI (fun i => evalI (Q i) v) ms
    rw [evalI_mulI, evalI_prodI Q v ms]

/-- **Value of a substitution.** -/
theorem evalI_substI (Q : Nat → PolI) (v : Nat → Int) :
    ∀ r, evalI (substI Q r) v = evalI r (fun i => evalI (Q i) v)
  | [] => rfl
  | (c, ms) :: r => by
    show evalI (scI c (prodI Q ms) ++ substI Q r) v = c * monI (fun i => evalI (Q i) v) ms + evalI r (fun i => evalI (Q i) v)
    rw [evalI_app, evalI_scI, evalI_prodI, evalI_substI Q v r]

/-- Π_{i ∈ ms} N i. -/
def nP (N : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i :: ms => N i * nP N ms

/-- Σ |c| · nP N ms. -/
def nS (N : Nat → Nat) : PolI → Nat
  | [] => 0
  | (c, ms) :: r => c.natAbs * nP N ms + nS N r

theorem norm_prodI (Q : Nat → PolI) : ∀ ms, norm (prodI Q ms) = nP (fun i => norm (Q i)) ms
  | [] => rfl
  | i :: ms => by
    show norm (mulI (Q i) (prodI Q ms)) = norm (Q i) * nP (fun i => norm (Q i)) ms
    rw [norm_mulI, norm_prodI Q ms]

/-- **Exact norm of a substitution.** -/
theorem norm_substI (Q : Nat → PolI) : ∀ r, norm (substI Q r) = nS (fun i => norm (Q i)) r
  | [] => rfl
  | (c, ms) :: r => by
    show norm (scI c (prodI Q ms) ++ substI Q r) = c.natAbs * nP (fun i => norm (Q i)) ms + nS (fun i => norm (Q i)) r
    rw [norm_app, norm_scI, norm_prodI, norm_substI Q r]

/-- every mask has at most D entries. -/
def degLe (D : Nat) : PolI → Prop
  | [] => True
  | (_, ms) :: r => ms.length ≤ D ∧ degLe D r

theorem one_le_pow {B : Nat} (hB : 1 ≤ B) : ∀ D : Nat, 1 ≤ B ^ D
  | 0 => Nat.le_refl 1
  | D + 1 => by
    show 1 ≤ B ^ D * B
    exact Nat.le_trans hB (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm) (Nat.mul_le_mul_right B (one_le_pow hB D)))

theorem pow_mono {B : Nat} (hB : 1 ≤ B) : ∀ {a b : Nat}, a ≤ b → B ^ a ≤ B ^ b
  | a, b, h => by
    match Nat.le.dest h with
    | ⟨d, hd⟩ =>
      subst hd
      clear h
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        show B ^ a ≤ B ^ (a + d) * B
        exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hB))

theorem nP_le {N : Nat → Nat} {B : Nat} (hN : ∀ i, N i ≤ B) : ∀ ms, nP N ms ≤ B ^ ms.length
  | [] => Nat.le_refl 1
  | i :: ms => by
    show N i * nP N ms ≤ B ^ (ms.length + 1)
    show N i * nP N ms ≤ B ^ ms.length * B
    rw [Nat.mul_comm (B ^ ms.length) B]
    exact Nat.mul_le_mul (hN i) (nP_le hN ms)

/-- **Norm bound of a substitution.** -/
theorem norm_substI_le (Q : Nat → PolI) {B D : Nat} (hB : 1 ≤ B) (hQ : ∀ i, norm (Q i) ≤ B) :
    ∀ r, degLe D r → norm (substI Q r) ≤ norm r * B ^ D
  | [], _ => Nat.zero_le _
  | (c, ms) :: r, ⟨hm, hr⟩ => by
    rw [norm_substI]
    show c.natAbs * nP (fun i => norm (Q i)) ms + nS (fun i => norm (Q i)) r ≤ (c.natAbs + norm r) * B ^ D
    have h1 : c.natAbs * nP (fun i => norm (Q i)) ms ≤ c.natAbs * B ^ D :=
      Nat.mul_le_mul_left _ (Nat.le_trans (nP_le hQ ms) (pow_mono hB hm))
    have h2 : nS (fun i => norm (Q i)) r ≤ norm r * B ^ D := by
      have := norm_substI_le Q hB hQ r hr
      rw [norm_substI] at this
      exact this
    have e : (c.natAbs + norm r) * B ^ D = c.natAbs * B ^ D + norm r * B ^ D := by
      generalize c.natAbs = A; generalize norm r = R; generalize B ^ D = P; lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2

end LibAccSubstI

#print axioms LibAccSubstI.evalI_prodI
#print axioms LibAccSubstI.evalI_substI
#print axioms LibAccSubstI.norm_prodI
#print axioms LibAccSubstI.norm_substI
#print axioms LibAccSubstI.pow_mono
#print axioms LibAccSubstI.nP_le
#print axioms LibAccSubstI.norm_substI_le

#print axioms LibAccSubstI.one_le_pow
