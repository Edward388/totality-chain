/-
  lib/BxPowLC.lean — T46 shared library (G1370): iterated binomial convolutions (Davenport–Pólya powers).

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    bx_pos        u, v > 0 ⇒ bx n u v > 0
    bpow A m      bpow A 0 = A, bpow A (m+1) = (n ↦ bx n A (bpow A m))   (EGF powers)
    bpow_pos      A > 0 ⇒ bpow A m > 0
    bpow_lc       A > 0 log-concave ⇒ every bpow A m is log-concave   (LibDavenportPolya.davenport_polya)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DavenportPolya

namespace LibBxPowLC
open DetChain LibRing YMChain LibDavenportPolya

variable {R : Type} (K : CRing R) (O : ORing K)

theorem add_pos' (a b : R) (ha : Pos K O a) (hb : Pos K O b) : Pos K O (K.add a b) := by
  refine ⟨LibPascalLC.congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ha.1 hb.1), fun h => ha.2 ?_⟩
  have l := O.add_le_add _ _ _ _ (O.le_refl a) hb.1
  rw [show K.add a K.zero = a by lib_ring, h] at l
  exact O.le_antisymm _ _ l ha.1

theorem bx_pos : ∀ (n : Nat) (u v : Nat → R), (∀ k, Pos K O (u k)) → (∀ k, Pos K O (v k)) → Pos K O (bx K n u v)
  | 0, u, v, hu, hv => ⟨O.mul_nonneg _ _ (hu 0).1 (hv 0).1, fun h => (hv 0).2 (O.pos_mul_eq_zero _ _ (hu 0).1 (hu 0).2 h)⟩
  | n + 1, u, v, hu, hv => add_pos' K O _ _ (bx_pos n _ v (fun k => hu (k + 1)) hv) (bx_pos n u _ hu (fun k => hv (k + 1)))

def bpow (A : Nat → R) : Nat → Nat → R
  | 0 => A
  | m + 1 => fun n => bx K n A (bpow A m)

theorem bpow_pos (A : Nat → R) (ha : ∀ k, Pos K O (A k)) : ∀ m k, Pos K O (bpow K A m k)
  | 0, k => ha k
  | m + 1, k => bx_pos K O k A (bpow K A m) ha (bpow_pos A ha m)

/-- **Binomial-convolution powers of a positive log-concave sequence are log-concave.** -/
theorem bpow_lc (h10 : K.one ≠ K.zero) (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) :
    ∀ m k, O.le (K.mul (bpow K A m k) (bpow K A m (k + 2))) (K.mul (bpow K A m (k + 1)) (bpow K A m (k + 1)))
  | 0, k => hla k
  | m + 1, k => davenport_polya K O h10 A (bpow K A m) ha hla (bpow_pos K O A ha m) (bpow_lc h10 A ha hla m) k

end LibBxPowLC

#print axioms LibBxPowLC.bx_pos
#print axioms LibBxPowLC.bpow_pos
#print axioms LibBxPowLC.bpow_lc

#print axioms LibBxPowLC.add_pos'
