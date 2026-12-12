/-
  lib/EulerChar5.lean — T46 shared library: Euler characteristic of a five-term exact sequence
  0 → A →α B →β C →γ D →δ E → 0 (action form). With bases EI1 of im β = ker γ (k1 columns in C) and EI2 of
  im γ = ker δ (k2 columns in D) with lifts LI2 (γ LI2 = EI2), C has the basis (EI1, LI2) of size k1 + k2.
  B (size p + k1) and D (size k2 + r) are the two end cases of lib/EulerChar4 (euler_span_B/indep_B with EI1,
  euler_span_C/indep_C with EI2), so dim A − dim B + dim C − dim D + dim E = 0.
    euler_span_mid, euler_indep_mid   EI1 w + LI2 v spans C and is independent
    euler5_count                       p + (k1 + k2) + r = (p + k1) + (k2 + r)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerChar4

namespace LibEulerChar5
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibEulerChar4

variable {R : Type} (K : CRing R)

section M
variable (nc nd ne k1 k2 : Nat) (γ δ EI1 EI2 LI2 : Nat → Nat → R)

/-- **C is spanned by EI1 w + LI2 v.** -/
theorem euler_span_mid
    (spanI1 : ∀ z, Ker K nd nc γ z → ∃ w, VEq nc (mvec (toSemi K) k1 EI1 w) z)
    (spanI2 : ∀ x, Ker K ne nd δ x → ∃ v, VEq nd (mvec (toSemi K) k2 EI2 v) x)
    (dg : ∀ z i, i < ne → mvec (toSemi K) nd δ (mvec (toSemi K) nc γ z) i = K.zero)
    (lift2 : ∀ v i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) k2 LI2 v) i = mvec (toSemi K) k2 EI2 v i)
    (z : Nat → R) : ∃ w v, VEq nc (famC K k1 k2 EI1 LI2 w v) z := by
  obtain ⟨v, hv⟩ := spanI2 (mvec (toSemi K) nc γ z) (fun i hi => dg z i hi)
  have hk : Ker K nd nc γ (vadd K z (vneg K (mvec (toSemi K) k2 LI2 v))) := fun i hi => by
    rw [mvec_add, mvec_neg, lift2 v i hi, hv i hi]; lib_ring
  obtain ⟨w, hw⟩ := spanI1 _ hk
  refine ⟨w, v, fun i hi => ?_⟩
  show K.add (mvec (toSemi K) k1 EI1 w i) (mvec (toSemi K) k2 LI2 v i) = z i
  rw [hw i hi]
  show K.add (K.add (z i) (K.neg (mvec (toSemi K) k2 LI2 v i))) (mvec (toSemi K) k2 LI2 v i) = z i
  lib_ring

/-- **The family on C is independent.** -/
theorem euler_indep_mid
    (ind1 : ∀ w, Ker K nc k1 EI1 w → VEq k1 w (vzero K))
    (ind2 : ∀ v, Ker K nd k2 EI2 v → VEq k2 v (vzero K))
    (lift2 : ∀ v i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) k2 LI2 v) i = mvec (toSemi K) k2 EI2 v i)
    (g1 : ∀ w i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) k1 EI1 w) i = K.zero)
    (w v : Nat → R) (h : VEq nc (famC K k1 k2 EI1 LI2 w v) (vzero K)) :
    VEq k1 w (vzero K) ∧ VEq k2 v (vzero K) :=
  euler_indep_C K nc nd k1 k2 γ EI1 EI2 LI2 ind2 ind1 lift2 g1 w v h

end M

/-- **Alternating count for five terms, in additive form.** -/
theorem euler5_count (p k1 k2 r : Nat) : p + (k1 + k2) + r = (p + k1) + (k2 + r) := by
  rw [Nat.add_assoc p (k1 + k2) r, Nat.add_assoc k1 k2 r, Nat.add_assoc p k1 (k2 + r)]

end LibEulerChar5

#print axioms LibEulerChar5.euler_span_mid
#print axioms LibEulerChar5.euler_indep_mid
#print axioms LibEulerChar5.euler5_count
