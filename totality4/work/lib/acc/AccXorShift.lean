/-
  lib/acc/AccXorShift.lean — T46 shared library, P vs NP cell 5' (round 1573, route F1 step 5c). Sums over all
  Boolean vectors and row tuples are invariant under XOR with a fixed vector or tuple, over any commutative ring.
    sum over allV k of f (xorV a v) = sum over allV k of f v                (xorV_shift)
    sum over allT k r of g (xorT A t) = sum over allT k r of g t            (xorT_shift)
  so with gip_bias (AccGipBias), for every fixed tuple A the signed GIP sum of A xor t over all t is
  (sum over allV k of sgn (AND v))^r (gip_shift_bias): the average over x1 of the cube sign for fixed x0.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGipDiffRows
namespace LibAccXorShift
set_option autoImplicit false
open DetChain LibAccDiscStep
open LibAccGipBias (sgn andL gipT pre allV cr allT pw sL_app sL_pre sL_mapc gip_bias)

variable {R : Type} (K : CRing R)

def xorV : List Bool → List Bool → List Bool
  | [], v => v
  | _ :: _, [] => []
  | b :: a, c :: v => xor b c :: xorV a v

def xorT : List (List Bool) → List (List Bool) → List (List Bool)
  | [], t => t
  | _ :: _, [] => []
  | a :: A, v :: t => xorV a v :: xorT A t

theorem xorV_shift : ∀ (k : Nat) (a : List Bool) (f : List Bool → R),
    sL K (fun v => f (xorV a v)) (allV k) = sL K f (allV k)
  | _, [], f => rfl
  | 0, _ :: _, f => by
    show K.add (f (xorV _ [])) K.zero = K.add (f []) K.zero
    rfl
  | k + 1, b :: a, f => by
    show sL K (fun v => f (xorV (b :: a) v)) (pre true (allV k) ++ pre false (allV k))
      = sL K f (pre true (allV k) ++ pre false (allV k))
    rw [sL_app, sL_app, sL_pre, sL_pre, sL_pre, sL_pre]
    have e1 : ∀ c : Bool, sL K (fun v => f (xorV (b :: a) (c :: v))) (allV k) = sL K (fun v => f (xor b c :: v)) (allV k) :=
      fun c => xorV_shift k a (fun v => f (xor b c :: v))
    rw [e1 true, e1 false]
    cases b
    · rfl
    · show K.add (sL K (fun v => f (false :: v)) (allV k)) (sL K (fun v => f (true :: v)) (allV k))
        = K.add (sL K (fun v => f (true :: v)) (allV k)) (sL K (fun v => f (false :: v)) (allV k))
      exact K.add_comm _ _

theorem sL_cr (f : List (List Bool) → R) (ts : List (List (List Bool))) : ∀ vs : List (List Bool),
    sL K f (cr ts vs) = sL K (fun v => sL K (fun t => f (v :: t)) ts) vs
  | [] => rfl
  | v :: vs => by
    show sL K f ((ts.map (fun t => v :: t)) ++ cr ts vs) = K.add (sL K (fun t => f (v :: t)) ts) _
    rw [sL_app, sL_mapc, sL_cr f ts vs]

theorem xorT_shift (k : Nat) : ∀ (r : Nat) (A : List (List Bool)) (g : List (List Bool) → R),
    sL K (fun t => g (xorT A t)) (allT k r) = sL K g (allT k r)
  | _, [], g => rfl
  | 0, _ :: _, g => by
    show K.add (g (xorT _ [])) K.zero = K.add (g []) K.zero
    rfl
  | r + 1, a :: A, g => by
    show sL K (fun t => g (xorT (a :: A) t)) (cr (allT k r) (allV k)) = sL K g (cr (allT k r) (allV k))
    rw [sL_cr, sL_cr]
    have e1 : ∀ v, sL K (fun t => g (xorT (a :: A) (v :: t))) (allT k r) = sL K (fun t => g (xorV a v :: t)) (allT k r) :=
      fun v => xorT_shift k r A (fun t => g (xorV a v :: t))
    rw [sL_congr K _ _ e1 (allV k)]
    exact xorV_shift K k a (fun w => sL K (fun t => g (w :: t)) (allT k r))

/-- **gip_shift_bias**: for every fixed tuple A, the signed GIP sum of A xor t over all t is the bias power. -/
theorem gip_shift_bias (k r : Nat) (A : List (List Bool)) :
    sL K (fun t => sgn K (gipT (xorT A t))) (allT k r) = pw K (sL K (fun v => sgn K (andL v)) (allV k)) r := by
  rw [xorT_shift K k r A (fun t => sgn K (gipT t)), gip_bias]

end LibAccXorShift

#print axioms LibAccXorShift.xorV_shift
#print axioms LibAccXorShift.sL_cr
#print axioms LibAccXorShift.xorT_shift
#print axioms LibAccXorShift.gip_shift_bias
