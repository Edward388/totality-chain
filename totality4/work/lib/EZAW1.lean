/-
  lib/EZAW1.lean — T46 shared library: EZ after AW against the identity in low degree (agent1 SC S4e, Künneth).
  On X × Y with coding pr, projections p1, p2 and pr (p1 v) (p2 v) = v, the composite (EZ ∘ AW)^* of a cochain θ is
      ezaw n θ σ = Σ_(p ≤ n) EZ^*θ (front_p (p1 σ), back_p (p2 σ)).
    ezaw0          in degree 0 it is the identity
    ezaw1          in degree 1: (EZ∘AW)^*θ [u, w] − θ [u, w] = δθ [u, (p1 u, p2 w), w]   (the square split by its diagonal)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZCob

namespace LibEZAW1
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)

/-- (EZ ∘ AW)^* θ on an n-simplex σ of X × Y. -/
def ezaw (n : Nat) (θ : List Nat → R) (σ : List Nat) : R :=
  sum (toSemi K) (fun p => ezp K pr p (n - p) θ ((σ.map p1).take (p + 1)) ((σ.map p2).drop p)) (rng (n + 1))

theorem ezaw0 (hpr : ∀ v, pr (p1 v) (p2 v) = v) (θ : List Nat → R) (u : Nat) :
    ezaw K pr p1 p2 0 θ [u] = θ [u] := by
  show K.add (K.add (K.mul K.one (θ [pr (p1 u) (p2 u)])) K.zero) K.zero = θ [u]
  rw [hpr]; lib_ring

theorem ezaw1 (hpr : ∀ v, pr (p1 v) (p2 v) = v) (θ : List Nat → R) (u w : Nat) :
    sub K (ezaw K pr p1 p2 1 θ [u, w]) (θ [u, w]) = cob K 2 θ [u, pr (p1 u) (p2 w), w] := by
  show K.add (K.add (K.add (K.mul (K.mul K.one K.one) (θ [pr (p1 u) (p2 u), pr (p1 u) (p2 w)])) K.zero)
      (K.add (K.add (K.mul K.one (θ [pr (p1 u) (p2 w), pr (p1 w) (p2 w)])) K.zero) K.zero)) (K.neg (θ [u, w]))
    = K.add (K.mul K.one (θ [pr (p1 u) (p2 w), w])) (K.add (K.mul (K.neg K.one) (θ [u, w]))
        (K.add (K.mul (K.neg (K.neg K.one)) (θ [u, pr (p1 u) (p2 w)])) K.zero))
  rw [hpr u, hpr w]; lib_ring

end LibEZAW1

#print axioms LibEZAW1.ezaw0
#print axioms LibEZAW1.ezaw1
