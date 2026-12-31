/-
  lib/acc/AccDiscStep.lean — T46 shared library, P vs NP cell 5' (round 1568, route F1 step 3a). The Cauchy–Schwarz
  step of the discrepancy argument written with explicit double sums, over any commutative ring with a positive
  cone. sL f l is the sum of f over the list l. For a weight phi on U with phi^2 <= 1 and any H on U x V,
    (sum_u phi(u) sum_v H(u,v))^2 <= |U| * sum_u sum_v sum_v' H(u,v) H(u,v')        (disc_step)
  which removes the factor phi and doubles the V coordinate: one BNS step. sq_mono squares inequalities between
  nonnegative elements, for iterating the step. Reuses cnt, pr, one_remove (AccDiscCS).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDiscCS
namespace LibAccDiscStep
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscCS

variable {R : Type} (K : CRing R)

/-- the sum of f over a list. -/
def sL {X : Type} (f : X → R) : List X → R
  | [] => K.zero
  | x :: l => K.add (f x) (sL f l)

theorem sL_mul {X : Type} (f : X → R) (c : R) : ∀ l : List X, K.mul (sL K f l) c = sL K (fun x => K.mul (f x) c) l
  | [] => by show K.mul K.zero c = K.zero; lib_ring
  | x :: l => by
    show K.mul (K.add (f x) (sL K f l)) c = K.add (K.mul (f x) c) (sL K (fun x => K.mul (f x) c) l)
    rw [← sL_mul f c l]; lib_ring

theorem mul_sL {X : Type} (f : X → R) (c : R) : ∀ l : List X, K.mul c (sL K f l) = sL K (fun x => K.mul c (f x)) l
  | [] => by show K.mul c K.zero = K.zero; lib_ring
  | x :: l => by
    show K.mul c (K.add (f x) (sL K f l)) = K.add (K.mul c (f x)) (sL K (fun x => K.mul c (f x)) l)
    rw [← mul_sL f c l]; lib_ring

theorem sL_congr {X : Type} (f g : X → R) (h : ∀ x, f x = g x) : ∀ l : List X, sL K f l = sL K g l
  | [] => rfl
  | x :: l => by
    show K.add (f x) (sL K f l) = K.add (g x) (sL K g l)
    rw [h x, sL_congr f g h l]

/-- the square of a sum is the double sum. -/
theorem sq_sL {X : Type} (f : X → R) (l : List X) :
    K.mul (sL K f l) (sL K f l) = sL K (fun x => sL K (fun y => K.mul (f x) (f y)) l) l := by
  rw [sL_mul K f (sL K f l) l]
  exact sL_congr K _ _ (fun x => mul_sL K f (f x) l) l

theorem sB_pr {U : Type} (phi G : U → R) : ∀ l : List U, sB K (pr phi G l) = sL K (fun u => K.mul (G u) (G u)) l
  | [] => rfl
  | u :: l => by
    show K.add (K.mul (G u) (G u)) (sB K (pr phi G l)) = _
    rw [sB_pr phi G l]; rfl

theorem sC_pr {U : Type} (phi G : U → R) : ∀ l : List U, sC K (pr phi G l) = sL K (fun u => K.mul (phi u) (G u)) l
  | [] => rfl
  | u :: l => by
    show K.add (K.mul (phi u) (G u)) (sC K (pr phi G l)) = _
    rw [sC_pr phi G l]; rfl

/-- **disc_step**: one Cauchy–Schwarz step of the discrepancy argument. -/
theorem disc_step {U V : Type} (P : Pos K) (phi : U → R) (hphi : ∀ u, P.nn (sub K K.one (K.mul (phi u) (phi u))))
    (H : U → V → R) (lU : List U) (lV : List V) :
    P.nn (sub K (K.mul (cnt K lU) (sL K (fun u => sL K (fun v => sL K (fun w => K.mul (H u v) (H u w)) lV) lV) lU))
      (K.mul (sL K (fun u => K.mul (phi u) (sL K (H u) lV)) lU) (sL K (fun u => K.mul (phi u) (sL K (H u) lV)) lU))) := by
  have h := one_remove K P phi (fun u => sL K (H u) lV) hphi lU
  rw [sB_pr, sC_pr] at h
  rw [sL_congr K (fun u => sL K (fun v => sL K (fun w => K.mul (H u v) (H u w)) lV) lV)
    (fun u => K.mul (sL K (H u) lV) (sL K (H u) lV)) (fun u => (sq_sL K (H u) lV).symm) lU]
  exact h

/-- **sq_mono**: 0 <= A <= B implies A^2 <= B^2. -/
theorem sq_mono (P : Pos K) (A B : R) (hA : P.nn A) (hAB : P.nn (sub K B A)) :
    P.nn (sub K (K.mul B B) (K.mul A A)) := by
  have e : sub K (K.mul B B) (K.mul A A) = K.add (K.mul (sub K B A) (sub K B A)) (K.mul (castZ K 2) (K.mul A (sub K B A))) := by
    lib_ring
  rw [e]
  have h2 : P.nn (castZ K 2) := by
    have e2 : castZ K 2 = K.add (K.mul K.one K.one) (K.mul K.one K.one) := by lib_ring
    rw [e2]; exact P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)
  exact P.nn_add _ _ (P.nn_sq _) (P.nn_mul _ _ h2 (P.nn_mul _ _ hA hAB))

end LibAccDiscStep

#print axioms LibAccDiscStep.sL_mul
#print axioms LibAccDiscStep.mul_sL
#print axioms LibAccDiscStep.sL_congr
#print axioms LibAccDiscStep.sq_sL
#print axioms LibAccDiscStep.sB_pr
#print axioms LibAccDiscStep.sC_pr
#print axioms LibAccDiscStep.disc_step
#print axioms LibAccDiscStep.sq_mono
