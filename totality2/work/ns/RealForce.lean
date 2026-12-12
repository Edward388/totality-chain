/-
  ns/RealForce.lean — T37 cycle 1872 (goal G860d1): the Galerkin force of Cauchy coefficients is Cauchy. On a fixed
  finite mode list l, N_r(a, a) is a finite sum of products of coefficient components with fixed wave vectors, so
  componentwise Cauchy coefficients a_j(p) (p ∈ l, e.g. from RealCoef) give componentwise Cauchy forces N_r(a_j, a_j):
    c_lsum      finite sums of Cauchy sequences are Cauchy
    c_dot3      j ↦ ⟨u_j, w⟩ is Cauchy for a fixed vector w
    nl_cauchy   every component of j ↦ N_r(a_j, a_j) is Cauchy
  In the Cauchy reals (lib/CReal), whose operations are pointwise, this is N evaluated at the limit coefficients.
  Lean 4 core plus ns/RealIntegral (ofO), ns/GalerkinForce, lib/CauchyMul.
-/
import ns.RealIntegral
import ns.GalerkinForce
import lib.CauchyMul

namespace RealForce
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealIntegral FourierGalerkin
  GalerkinForce

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def CauchyV (u : Nat → V3 R) : Prop :=
  Cauchy K (posO K O) (fun j => (u j).x) ∧ Cauchy K (posO K O) (fun j => (u j).y) ∧ Cauchy K (posO K O) (fun j => (u j).z)

include mul_inv in
theorem c_add {s t : Nat → R} (hs : Cauchy K (posO K O) s) (ht : Cauchy K (posO K O) t) :
    Cauchy K (posO K O) (fun j => K.add (s j) (t j)) :=
  cauchy_add K (posO K O) (ofO K O inv mul_inv) hs ht

include mul_inv h10 in
theorem c_mul {s t : Nat → R} (hs : Cauchy K (posO K O) s) (ht : Cauchy K (posO K O) t) :
    Cauchy K (posO K O) (fun j => K.mul (s j) (t j)) :=
  cauchy_mul K (posO K O) (ofO K O inv mul_inv) h10 hs ht

include mul_inv h10 in
theorem c_cmul (c : R) {s : Nat → R} (hs : Cauchy K (posO K O) s) : Cauchy K (posO K O) (fun j => K.mul c (s j)) :=
  c_mul K O inv mul_inv h10 (cauchy_const K (posO K O) c) hs

include mul_inv in
theorem c_lsum (l : List I) (f : I → Nat → R) :
    (∀ p, p ∈ l → Cauchy K (posO K O) (f p)) → Cauchy K (posO K O) (fun j => lsum K (fun p => f p j) l) := by
  induction l with
  | nil => intro _; exact cauchy_const K (posO K O) K.zero
  | cons x l ih =>
    intro h
    exact c_add K O inv mul_inv (h x (List.Mem.head _)) (ih (fun p hp => h p (List.Mem.tail _ hp)))

include mul_inv h10 in
theorem c_dot3 (u : Nat → V3 R) (w : V3 R) (hu : CauchyV K O u) : Cauchy K (posO K O) (fun j => dot3 K (u j) w) := by
  have m := fun (c : R) (s : Nat → R) (hs : Cauchy K (posO K O) s) =>
    c_mul K O inv mul_inv h10 hs (cauchy_const K (posO K O) c)
  exact c_add K O inv mul_inv (c_add K O inv mul_inv (m w.x _ hu.1) (m w.y _ hu.2.1)) (m w.z _ hu.2.2)

include mul_inv h10 in
theorem c_coef (l : List I) (δ : I → I → I → R) (ι : R) (k : I → V3 R) (a : Nat → I → V3 R)
    (ha : ∀ p, p ∈ l → CauchyV K O (fun j => a j p)) (p q r : I) (hp : p ∈ l) :
    Cauchy K (posO K O) (fun j => coef K δ ι k (a j) p q r) :=
  c_cmul K O inv mul_inv h10 (δ p q r) (c_cmul K O inv mul_inv h10 ι (c_dot3 K O inv mul_inv h10 (fun j => a j p) (k q) (ha p hp)))

include mul_inv h10 in
theorem nl_cauchy (l : List I) (δ : I → I → I → R) (ι : R) (k : I → V3 R) (a : Nat → I → V3 R)
    (ha : ∀ p, p ∈ l → CauchyV K O (fun j => a j p)) (r : I) :
    CauchyV K O (fun j => Nl K l δ ι k (a j) (a j) r) := by
  refine ⟨?_, ?_, ?_⟩
  · exact c_lsum K O inv mul_inv l _ (fun p hp => c_lsum K O inv mul_inv l _ (fun q hq =>
      c_mul K O inv mul_inv h10 (c_coef K O inv mul_inv h10 l δ ι k a ha p q r hp) (ha q hq).1))
  · exact c_lsum K O inv mul_inv l _ (fun p hp => c_lsum K O inv mul_inv l _ (fun q hq =>
      c_mul K O inv mul_inv h10 (c_coef K O inv mul_inv h10 l δ ι k a ha p q r hp) (ha q hq).2.1))
  · exact c_lsum K O inv mul_inv l _ (fun p hp => c_lsum K O inv mul_inv l _ (fun q hq =>
      c_mul K O inv mul_inv h10 (c_coef K O inv mul_inv h10 l δ ι k a ha p q r hp) (ha q hq).2.2))

end Gen
end RealForce

#print axioms RealForce.c_lsum
#print axioms RealForce.c_dot3
#print axioms RealForce.c_coef
#print axioms RealForce.nl_cauchy
