/-
  ns/LogConvex.lean — T37 cycle 182: log-convexity of the Sobolev norms of a truncation, every order.

  Lean 4 core plus ns/SumCS (cs_sum, sq), NSChain (lsum, lsum_ext), lib/Ring (pw), lib/RingTac. For modes i with
  |k_i| = κ_i and amplitudes a_i, write H_j = Σ_i (κ_i^j a_i)². Then for every j
      H_{j+1}² ≤ H_j · H_{j+2}
  (Cauchy–Schwarz with A = κ^j a, B = κ^{j+2} a). j = 0 is Interp (Z² ≤ E P); j = 1 is P² ≤ Z·‖∇Δu‖². log H_j
  is convex in j: two norms control every norm between them, none above.
-/
import ns.SumCS

namespace LogConvex
open DetChain NSChain LibRing SumCS

variable {R : Type} (K : CRing R) {I : Type}

def H (κ a : I → R) (j : Nat) (l : List I) : R := lsum K (fun i => sq K (K.mul (pw K (κ i) j) (a i))) l

theorem logconvex (P : Cone K) (κ a : I → R) (j : Nat) (l : List I) :
    Le K P (sq K (H K κ a (j + 1) l)) (K.mul (H K κ a j l) (H K κ a (j + 2) l)) := by
  have cs := cs_sum K P (fun i => K.mul (pw K (κ i) j) (a i))
    (fun i => K.mul (K.mul (K.mul (pw K (κ i) j) (κ i)) (κ i)) (a i)) l
  have e1 : lsum K (fun i => K.mul (K.mul (pw K (κ i) j) (a i)) (K.mul (K.mul (K.mul (pw K (κ i) j) (κ i)) (κ i)) (a i))) l
      = H K κ a (j + 1) l :=
    lsum_ext K _ _ (fun i => by show _ = sq K (K.mul (K.mul (pw K (κ i) j) (κ i)) (a i)); unfold sq; lib_ring) l
  rw [e1] at cs
  exact cs

end LogConvex

#print axioms LogConvex.logconvex
