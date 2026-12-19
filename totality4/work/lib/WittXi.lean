/-
  lib/WittXi.lean — T46 shared library: θ(ξ) ≡ 0 for ξ = [f] − p, read on lifts over any commutative ring
  (lib/WittTheta): if f̂^(p^n) ≡ p mod p^(n+1) and ĉ ≡ [f̂] − p coordinatewise mod p, then w_n(ĉ) ≡ 0 mod p^(n+1).
    exXi              the expression x − (1 + … + 1)
    ghost_xi          w_n([f̂] − p) = f̂^(p^n) − p
    theta_xi          θ_n(ξ) ≡ 0 mod p^(n+1)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittTheta
import lib.WittFVp

namespace LibWittXi
open DetChain LibRing LibZp LibGhostInt LibWittFun LibWittAny LibWittVT LibFrobLift LibWittGhostCong LibWittFVp

/-- x − (1 + … + 1). -/
def exXi (k : Nat) : Ex := .add (.v .x) (.neg (exN (k + 2)))

variable {R : Type} (K : CRing R) {k : Nat} (hp : Prime1 (k + 1))

/-- **w_n([f] − p) = f^(p^n) − p.** -/
theorem ghost_xi (f : R) (n : Nat) :
    ghost K k (opW hp K (exXi k) (pr (teich K f) (teich K f))) n = sub K (pw K f (Nat.pow (k + 2) n)) (castN K (k + 2)) := by
  rw [op_ghost]
  show K.add (ghost K k (teich K f) n) (K.neg (evE K _ (exN (k + 2)))) = _
  rw [evE_exN, ghost_teich]; rfl

/-- **θ(ξ) ≡ 0.** -/
theorem theta_xi (f : R) (c : Nat → R) (n : Nat)
    (hf : Div K (castN K (k + 2)) (n + 1) (sub K (pw K f (Nat.pow (k + 2) n)) (castN K (k + 2))))
    (hc : ∀ i, i < n + 1 → Div K (castN K (k + 2)) 1 (sub K (c i) (opW hp K (exXi k) (pr (teich K f) (teich K f)) i))) :
    Div K (castN K (k + 2)) (n + 1) (ghost K k c n) := by
  obtain ⟨s, hs⟩ := ghost_of_cong K k hp c _ n hc
  obtain ⟨t, ht⟩ := hf
  rw [ghost_xi K hp f n] at hs
  refine ⟨K.add s t, ?_⟩
  have e : ghost K k c n = K.add (sub K (ghost K k c n) (sub K (pw K f (Nat.pow (k + 2) n)) (castN K (k + 2))))
      (sub K (pw K f (Nat.pow (k + 2) n)) (castN K (k + 2))) := by unfold sub; lib_ring
  rw [e, hs, ht]; generalize pw K (castN K (k + 2)) (n + 1) = v; lib_ring

end LibWittXi

#print axioms LibWittXi.exXi
#print axioms LibWittXi.ghost_xi
#print axioms LibWittXi.theta_xi
