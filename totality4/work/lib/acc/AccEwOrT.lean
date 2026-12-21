/-
  lib/acc/AccEwOrT.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2: the t-round Razborov–Smolensky OR over
  F_2 on gate functions. Rounds are masks a^1 … a^t; the approximation is "some round has odd parity a^s · y".
    vals, dotF, orRF          child values, one round as a function of x, the t-round OR as a function of x
    or_fail                   y has a true entry ⇒ 2^t · #{rounds τ : every round even} = (2^|y|)^t
    or_ok_zero                y all false ⇒ the approximation is false (right) for every τ
    deg_dotF, deg_orRF        children of degree ≤ D ⇒ one round has degree ≤ D, t rounds degree ≤ t·D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwParity

namespace LibAccEwOrT
open LibAccSmallBias LibAccFqRounds LibAccEwSplit LibAccEwHit LibAccEwSZ LibAccEwDegOps LibAccEwParity LibAccEwParam

/-- t-round failure at the value vector y: every round has even parity. -/
def failR (y : List Bool) (τ : List (List Bool)) : Bool := allB (fun a => !dotB a y) τ

/-- **t rounds fail on a fraction 2^(−t).** -/
theorem or_fail (y : List Bool) (hy : orL y = true) (t : Nat) :
    2 ^ t * sumS (fun τ => LibAccMultilin.bv (failR y τ)) (tupL (cube y.length) t) = (2 ^ y.length) ^ t := by
  show 2 ^ t * sumS (fun τ => LibAccMultilin.bv (allB (fun a => !dotB a y) τ)) (tupL (cube y.length) t) = _
  rw [cnt_tup, ← LibAccEwProb.cnt_bridge, ← mul_pow', par_half y hy]

theorem or_ok_zero (y : List Bool) (hy : orL y = false) : ∀ τ : List (List Bool), anyB (fun a => dotB a y) τ = false
  | [] => rfl
  | a :: τ => by
    show (dotB a y || anyB (fun a => dotB a y) τ) = false
    rw [par_zero y a hy]; exact or_ok_zero y hy τ

/-- child values at x. -/
def vals (gs : List (List Bool → Bool)) (x : List Bool) : List Bool := gs.map (fun g => g x)

/-- one round as a function. -/
def dotF (a : List Bool) (gs : List (List Bool → Bool)) : List Bool → Bool := fun x => dotB a (vals gs x)

/-- t rounds as a function. -/
def orRF (τ : List (List Bool)) (gs : List (List Bool → Bool)) : List Bool → Bool :=
  fun x => anyB (fun a => dotB a (vals gs x)) τ

/-- all children have degree ≤ D. -/
def AllDeg (ell D : Nat) : List (List Bool → Bool) → Prop
  | [] => True
  | g :: gs => DegB ell D g ∧ AllDeg ell D gs

theorem deg_dotF (ell D : Nat) : ∀ (a : List Bool) (gs : List (List Bool → Bool)), AllDeg ell D gs → DegB ell D (dotF a gs)
  | [], _, _ => deg_ext ell D (constF false) _ (fun _ _ => rfl) (deg_zero ell D _ (fun _ _ => rfl))
  | _ :: _, [], _ => deg_ext ell D (constF false) _ (fun _ _ => rfl) (deg_zero ell D _ (fun _ _ => rfl))
  | c :: a, g :: gs, ⟨hg, hgs⟩ => by
    have h1 : DegB ell D (andF (constF c) g) := by
      have := deg_and ell 0 D _ _ (deg_const c ell) hg
      rw [Nat.zero_add] at this; exact this
    exact deg_ext ell D _ _ (fun _ _ => rfl) (deg_xor ell D _ _ h1 (deg_dotF ell D a gs hgs))

/-- **t rounds have degree ≤ t·D.** -/
theorem deg_orRF (ell D : Nat) (gs : List (List Bool → Bool)) (hg : AllDeg ell D gs) :
    ∀ τ : List (List Bool), DegB ell (τ.length * D) (orRF τ gs)
  | [] => by
    rw [show ([] : List (List Bool)).length * D = 0 from Nat.zero_mul D]
    exact deg_ext ell 0 (constF false) _ (fun _ _ => rfl) (deg_const false ell)
  | a :: τ => by
    have h1 := deg_dotF ell D a gs hg
    have h2 := deg_orRF ell D gs hg τ
    -- a ∨ b = ¬(¬a ∧ ¬b)
    have h3 := deg_not ell _ _ (deg_and ell D (τ.length * D) _ _ (deg_not ell D _ h1) (deg_not ell _ _ h2))
    have e : D + τ.length * D = (τ.length + 1) * D := by
      generalize τ.length = n; lib_nat
    rw [e] at h3
    exact deg_ext ell _ _ _ (fun x _ => by
      show (!((!dotB a (vals gs x)) && !anyB (fun a => dotB a (vals gs x)) τ)) = (dotB a (vals gs x) || anyB (fun a => dotB a (vals gs x)) τ)
      cases dotB a (vals gs x) <;> cases anyB (fun a => dotB a (vals gs x)) τ <;> rfl) h3

end LibAccEwOrT

#print axioms LibAccEwOrT.or_fail
#print axioms LibAccEwOrT.or_ok_zero
#print axioms LibAccEwOrT.deg_dotF
#print axioms LibAccEwOrT.deg_orRF
