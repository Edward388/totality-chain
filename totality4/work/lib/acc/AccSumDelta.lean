/-
  lib/acc/AccSumDelta.lean — T46 shared library, P vs NP cell 5' (round 1575, route F1 step 6b). Sum tools for the
  two-player discrepancy bound, over any commutative ring, for the list sum sL (AccDiscStep):
    sL_zero, sL_add, sL_swap (exchange of a double sum),
    eqL v w (equality of Boolean lists), allZ_xor: allZ (xorV v w) = eqL v w for lists of equal length,
    delta_sum: sum over w in allV n of f w * (if eqL v w then c else 0) = f v * c when v has length n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIpOrth
namespace LibAccSumDelta
set_option autoImplicit false
open DetChain LibRing LibAccDiscStep
open LibAccGipBias (pre allV sL_app sL_pre)
open LibAccXorShift (xorV)
open LibAccIpOrth (allZ lenN)

variable {R : Type} (K : CRing R)

theorem sL_zero {X : Type} : ∀ l : List X, sL K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by
    show K.add K.zero (sL K (fun _ => K.zero) l) = K.zero
    rw [sL_zero l]; lib_ring

theorem sL_add {X : Type} (f g : X → R) : ∀ l : List X, sL K (fun x => K.add (f x) (g x)) l = K.add (sL K f l) (sL K g l)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | x :: l => by
    show K.add (K.add (f x) (g x)) (sL K (fun x => K.add (f x) (g x)) l) = K.add (K.add (f x) (sL K f l)) (K.add (g x) (sL K g l))
    rw [sL_add f g l]; lib_ring

theorem sL_swap {X Y : Type} (f : X → Y → R) (ly : List Y) : ∀ lx : List X,
    sL K (fun x => sL K (fun y => f x y) ly) lx = sL K (fun y => sL K (fun x => f x y) lx) ly
  | [] => (sL_zero K ly).symm
  | x :: lx => by
    show K.add (sL K (fun y => f x y) ly) (sL K (fun x => sL K (fun y => f x y) ly) lx)
      = sL K (fun y => K.add (f x y) (sL K (fun x => f x y) lx)) ly
    rw [sL_swap f ly lx, sL_add]

def eqL : List Bool → List Bool → Bool
  | [], [] => true
  | a :: x, b :: y => (a == b) && eqL x y
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem allZ_xor : ∀ v w : List Bool, lenN v = lenN w → allZ (xorV v w) = eqL v w
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: v, b :: w, h => by
    show (!(xor a b) && allZ (xorV v w)) = ((a == b) && eqL v w)
    rw [allZ_xor v w (Nat.succ.inj h)]
    cases a <;> cases b <;> rfl

/-- **delta_sum**: summing against the indicator of w = v picks out the value at v. -/
theorem delta_sum (c : R) : ∀ (n : Nat) (v : List Bool) (f : List Bool → R), lenN v = n →
    sL K (fun w => K.mul (f w) (cond (eqL v w) c K.zero)) (allV n) = K.mul (f v) c
  | 0, [], f, _ => by
    show K.add (K.mul (f []) c) K.zero = K.mul (f []) c
    lib_ring
  | 0, _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, b :: v, f, h => by
    have hv : lenN v = n := Nat.succ.inj h
    show sL K (fun w => K.mul (f w) (cond (eqL (b :: v) w) c K.zero)) (pre true (allV n) ++ pre false (allV n)) = _
    rw [sL_app, sL_pre, sL_pre]
    have z : ∀ d : Bool, (b == d) = false →
        sL K (fun w => K.mul (f (d :: w)) (cond (eqL (b :: v) (d :: w)) c K.zero)) (allV n) = K.zero := fun d hd => by
      rw [sL_congr K _ (fun _ => K.zero) (fun w => by
        show K.mul (f (d :: w)) (cond ((b == d) && eqL v w) c K.zero) = K.zero
        rw [hd]; show K.mul (f (d :: w)) K.zero = K.zero; lib_ring) (allV n)]
      exact sL_zero K (allV n)
    have o : ∀ d : Bool, (b == d) = true →
        sL K (fun w => K.mul (f (d :: w)) (cond (eqL (b :: v) (d :: w)) c K.zero)) (allV n) = K.mul (f (b :: v)) c := fun d hd => by
      have hbd : b = d := by cases b <;> cases d <;> first | rfl | exact absurd hd (fun e => Bool.noConfusion e)
      rw [sL_congr K _ (fun w => K.mul (f (d :: w)) (cond (eqL v w) c K.zero)) (fun w => by
        show K.mul (f (d :: w)) (cond ((b == d) && eqL v w) c K.zero) = _
        rw [hd]; rfl) (allV n), delta_sum c n v (fun w => f (d :: w)) hv, hbd]
    cases b
    · rw [z true rfl, o false rfl]; lib_ring
    · rw [o true rfl, z false rfl]; lib_ring

end LibAccSumDelta

#print axioms LibAccSumDelta.sL_zero
#print axioms LibAccSumDelta.sL_add
#print axioms LibAccSumDelta.sL_swap
#print axioms LibAccSumDelta.allZ_xor
#print axioms LibAccSumDelta.delta_sum
