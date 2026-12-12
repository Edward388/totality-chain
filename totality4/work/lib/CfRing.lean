/-
  lib/CfRing.lean — T46 shared library: ring laws for coefficient lists (lib/Poly addP, mulP) read through
  the coefficients cf (any commutative ring), via the Cauchy product of lib/ConvAnti / lib/ConvAssoc.
    conv_zero_l       conv 0 b = 0
    cf_mulP_conv      cf (p q) T = conv (cf p) (cf q) T          (induction on p, no sums)
    cf_mulP_congr     cf p = cf p', cf q = cf q' ⇒ cf (p q) = cf (p' q')
    cf_mulP_assoc     cf ((a b) c) = cf (a (b c))
    cf_mulP_addP_l/r  distributivity
    cf_mulP_mulC      cf ((c·p) q) = c · cf (p q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAssoc
import lib.ResMulFirstAll

namespace LibCfRing
open DetChain LibRing LibPoly LibSylvRes LibCfMul LibSylvScal LibConvAnti LibConvAssoc

variable {R : Type} (K : CRing R)

theorem conv_zero_l : ∀ (T : Nat) (b : Nat → R), conv K (fun _ => K.zero) b T = K.zero
  | 0, _ => by show K.mul K.zero _ = K.zero; lib_ring
  | T + 1, b => by
    show K.add (K.mul K.zero _) (conv K (fun _ => K.zero) b T) = K.zero
    rw [conv_zero_l T b]; lib_ring

theorem cf_mulP_conv (q : List R) : ∀ (p : List R) (T : Nat), cf K (mulP K p q) T = conv K (cf K p) (cf K q) T
  | [], T => (conv_zero_l K T (cf K q)).symm.trans (conv_ext_l K _ _ _ (fun _ => rfl) T)
  | a :: p, 0 => by
    show cf K (addP K (mulC K a q) (K.zero :: mulP K p q)) 0 = K.mul a (cf K q 0)
    rw [cf_addP, cf_mulC]
    show K.add _ K.zero = _
    lib_ring
  | a :: p, T + 1 => by
    show cf K (addP K (mulC K a q) (K.zero :: mulP K p q)) (T + 1) = K.add (K.mul a (cf K q (T + 1))) (conv K (cf K p) (cf K q) T)
    rw [cf_addP, cf_mulC]
    show K.add _ (cf K (mulP K p q) T) = _
    rw [cf_mulP_conv q p T]

theorem conv_ext_r (a b b' : Nat → R) (h : ∀ j, b j = b' j) (T : Nat) : conv K a b T = conv K a b' T := by
  rw [conv_comm K a b, conv_comm K a b']
  exact conv_ext_l K b b' a h T

theorem cf_mulP_congr (p p' q q' : List R) (hp : ∀ j, cf K p j = cf K p' j) (hq : ∀ j, cf K q j = cf K q' j) (T : Nat) :
    cf K (mulP K p q) T = cf K (mulP K p' q') T := by
  rw [cf_mulP_conv, cf_mulP_conv, conv_ext_l K _ _ _ hp, conv_ext_r K _ _ _ hq]

/-- **Associativity, coefficientwise.** -/
theorem cf_mulP_assoc (a b c : List R) (T : Nat) :
    cf K (mulP K (mulP K a b) c) T = cf K (mulP K a (mulP K b c)) T := by
  rw [cf_mulP_conv, cf_mulP_conv, conv_ext_l K _ _ _ (cf_mulP_conv K b a), conv_assoc,
    conv_ext_r K _ _ _ (fun j => (cf_mulP_conv K c b j).symm)]

theorem cf_mulP_addP_l (a a' b : List R) (T : Nat) :
    cf K (mulP K (addP K a a') b) T = K.add (cf K (mulP K a b) T) (cf K (mulP K a' b) T) := by
  rw [cf_mulP_conv, cf_mulP_conv, cf_mulP_conv, conv_ext_l K _ _ _ (cf_addP K a a'), conv_add_l]

theorem cf_mulP_addP_r (a b b' : List R) (T : Nat) :
    cf K (mulP K a (addP K b b')) T = K.add (cf K (mulP K a b) T) (cf K (mulP K a b') T) := by
  rw [LibResMulFirstAll.cf_mulP_comm, cf_mulP_addP_l, LibResMulFirstAll.cf_mulP_comm K b a,
    LibResMulFirstAll.cf_mulP_comm K b' a]

theorem cf_mulP_mulC (c : R) (p q : List R) (T : Nat) :
    cf K (mulP K (mulC K c p) q) T = K.mul c (cf K (mulP K p q) T) := by
  rw [cf_mulP_conv, cf_mulP_conv, conv_ext_l K _ (fun j => K.mul c (cf K p j)) _ (cf_mulC K c p), conv_smul_l]

end LibCfRing

#print axioms LibCfRing.conv_zero_l
#print axioms LibCfRing.cf_mulP_conv
#print axioms LibCfRing.conv_ext_r
#print axioms LibCfRing.cf_mulP_congr
#print axioms LibCfRing.cf_mulP_assoc
#print axioms LibCfRing.cf_mulP_addP_l
#print axioms LibCfRing.cf_mulP_addP_r
#print axioms LibCfRing.cf_mulP_mulC
