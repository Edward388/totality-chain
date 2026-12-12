/-
  lib/MaskHomog.lean — T46 shared library (G1940a): homogeneity in a chosen set of variables. For a mask (list of Bool),
  if every monomial of the normal form has total degree d in the masked variables, then scaling only the masked
  variables by t multiplies the value by t^d. This moves a single variable (with a homogenizing variable w) to a
  subinterval: q·x_i = l + t ⇒ Q = P_h(…, l + t, …, q) = q^d·P(…, x_i, …).

    sumMask, homogMaskP, homogMaskF, scMask, evM_scMask, evP_scMask, homog_mask_scale
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DegBound

namespace LibMaskHomog
open DetChain LibRing YMChain LibBernSub LibHandelman LibPolyN LibPolyNFast LibDegBound

def sumMask : List Bool → List Nat → Nat
  | _, [] => 0
  | [], _ :: _ => 0
  | true :: ms, k :: ks => k + sumMask ms ks
  | false :: ms, _ :: ks => sumMask ms ks

def homogMaskP (mask : List Bool) (d : Nat) : List (Int × List Nat) → Bool
  | [] => true
  | t :: p => Nat.beq (sumMask mask t.2) d && homogMaskP mask d p

def homogMaskF (mask : List Bool) (d : Nat) (e : PEN) : Bool := homogMaskP mask d (toPF e)

section
variable {R : Type} (K : CRing R)

def scMask (t : R) : List Bool → List R → List R
  | _, [] => []
  | [], x :: xs => x :: xs
  | true :: ms, x :: xs => K.mul t x :: scMask t ms xs
  | false :: ms, x :: xs => x :: scMask t ms xs

theorem evM_nil_mask (t : R) : ∀ (mask : List Bool) (m : List Nat), evM K [] m = K.mul (pw K t (sumMask mask m)) (evM K [] m)
  | [], [] => by show K.one = K.mul K.one K.one; lib_ring
  | _ :: _, [] => by show K.one = K.mul K.one K.one; lib_ring
  | [], _ :: _ => by show evM K [] _ = K.mul K.one _; generalize evM K [] _ = E; lib_ring
  | false :: ms, k :: ks => by
    show K.mul (pw K K.zero k) (evM K [] ks) = K.mul (pw K t (sumMask ms ks)) (K.mul (pw K K.zero k) (evM K [] ks))
    have ih := evM_nil_mask t ms ks
    have e1 : K.mul (pw K K.zero k) (evM K [] ks) = K.mul (pw K K.zero k) (K.mul (pw K t (sumMask ms ks)) (evM K [] ks)) :=
      congrArg (K.mul (pw K K.zero k)) ih
    refine e1.trans ?_; generalize pw K K.zero k = P; generalize pw K t (sumMask ms ks) = T; generalize evM K [] ks = E; lib_ring
  | true :: ms, 0 :: ks => by
    show K.mul (pw K K.zero 0) (evM K [] ks) = K.mul (pw K t (0 + sumMask ms ks)) (K.mul (pw K K.zero 0) (evM K [] ks))
    rw [Nat.zero_add]
    have ih := evM_nil_mask t ms ks
    have e1 : K.mul (pw K K.zero 0) (evM K [] ks) = K.mul (pw K K.zero 0) (K.mul (pw K t (sumMask ms ks)) (evM K [] ks)) :=
      congrArg (K.mul (pw K K.zero 0)) ih
    refine e1.trans ?_; generalize pw K K.zero 0 = P; generalize pw K t (sumMask ms ks) = T; generalize evM K [] ks = E; lib_ring
  | true :: ms, (j + 1) :: ks => by
    show K.mul (K.mul (pw K K.zero j) K.zero) (evM K [] ks)
      = K.mul (pw K t (j + 1 + sumMask ms ks)) (K.mul (K.mul (pw K K.zero j) K.zero) (evM K [] ks))
    generalize pw K K.zero j = P; generalize evM K [] ks = E; generalize pw K t (j + 1 + sumMask ms ks) = T; lib_ring

theorem evM_scMask (t : R) : ∀ (mask : List Bool) (env : List R) (m : List Nat),
    evM K (scMask K t mask env) m = K.mul (pw K t (sumMask mask m)) (evM K env m)
  | [], [], m => evM_nil_mask K t [] m
  | _ :: ms, [], m => evM_nil_mask K t (_ :: ms) m
  | [], x :: xs, [] => by show K.one = K.mul K.one K.one; lib_ring
  | [], x :: xs, k :: ks => by
    show evM K (x :: xs) (k :: ks) = K.mul K.one _; generalize evM K (x :: xs) (k :: ks) = E; lib_ring
  | _ :: _, _ :: _, [] => by show K.one = K.mul K.one K.one; lib_ring
  | true :: ms, x :: xs, k :: ks => by
    show K.mul (pw K (K.mul t x) k) (evM K (scMask K t ms xs) ks) = K.mul (pw K t (k + sumMask ms ks)) (K.mul (pw K x k) (evM K xs ks))
    rw [LibEuler.mul_pw_r, evM_scMask t ms xs ks, LibChebPow.pw_add]
    generalize pw K t k = A; generalize pw K x k = B; generalize pw K t (sumMask ms ks) = C; generalize evM K xs ks = D; lib_ring
  | false :: ms, x :: xs, k :: ks => by
    show K.mul (pw K x k) (evM K (scMask K t ms xs) ks) = K.mul (pw K t (sumMask ms ks)) (K.mul (pw K x k) (evM K xs ks))
    rw [evM_scMask t ms xs ks]
    generalize pw K x k = B; generalize pw K t (sumMask ms ks) = C; generalize evM K xs ks = D; lib_ring

theorem evP_scMask (t : R) (mask : List Bool) (env : List R) (d : Nat) : ∀ p, homogMaskP mask d p = true →
    evP K (scMask K t mask env) p = K.mul (pw K t d) (evP K env p)
  | [], _ => by show K.zero = K.mul _ K.zero; generalize pw K t d = T; lib_ring
  | u :: p, h => by
    obtain ⟨h1, h2⟩ := and_true' h
    have hd : sumMask mask u.2 = d := Nat.eq_of_beq_eq_true h1
    show K.add (K.mul (castZ K u.1) (evM K (scMask K t mask env) u.2)) (evP K (scMask K t mask env) p)
      = K.mul (pw K t d) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env p))
    rw [evM_scMask, evP_scMask t mask env d p h2, hd]
    generalize castZ K u.1 = A; generalize pw K t d = T; generalize evM K env u.2 = M; generalize evP K env p = Q; lib_ring

/-- **Homogeneity in the masked variables:** e(scale masked variables by t) = t^d·e. -/
theorem homog_mask_scale (e : PEN) (mask : List Bool) (d : Nat) (h : homogMaskF mask d e = true) (t : R) (env : List R) :
    evalEN K (scMask K t mask env) e = K.mul (pw K t d) (evalEN K env e) := by
  rw [eval_toPF, eval_toPF]; exact evP_scMask K t mask env d _ h

end

/-- x₀²x₁ + x₀x₁w + x₁w² is homogeneous of degree 2 in (x₀, w) = variables 0 and 2. -/
theorem mask_ok : homogMaskF [true, false, true] 2
    (.add (.add (.mul (.pow (.v 0) 2) (.v 1)) (.mul (.mul (.v 0) (.v 1)) (.v 2))) (.mul (.v 1) (.pow (.v 2) 2))) = true := by
  decide +kernel

end LibMaskHomog

#print axioms LibMaskHomog.evM_nil_mask
#print axioms LibMaskHomog.evM_scMask
#print axioms LibMaskHomog.evP_scMask
#print axioms LibMaskHomog.homog_mask_scale
#print axioms LibMaskHomog.mask_ok
