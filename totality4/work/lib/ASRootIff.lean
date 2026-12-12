/-
  lib/ASRootIff.lean — T46 shared library: when x^p − x − a has a root in F_(p^e) (characteristic p):
    as_no_root    Tr_e(a) ≠ 0 ⇒ no c with c^(p^e) = c and c^p − c = a
    as_root_iff   nonzero elements invertible, more than p^e distinct elements of F_(p^(e+1)) in R, a ∈ F_(p^(e+1)):
                  (∃ c, c^(p^(e+1)) = c ∧ c^p − c = a) ↔ Tr_(e+1)(a) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.H90Full

namespace LibASRootIff
open DetChain LibRing LibASFrob LibAddH90 LibFixSubring

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem as_no_root (a : R) (e : Nat) (ha : trc K k a e ≠ K.zero) (c : R) (hcf : pw K c ((k + 1) ^ e) = c)
    (h : sub K (pw K c (k + 1)) c = a) : False :=
  ha (by rw [← h]; exact LibTraceAS.trc_as_zero K k hp hc c e hcf)

include hp hc in
theorem as_root_iff (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (k' : Nat) (hk : k = k' + 1) (e : Nat) (L : List R) (hd : LibPoly.Dist L) (hL : (k + 1) ^ e < L.length)
    (hfix : ∀ θ, θ ∈ L → pw K θ ((k + 1) ^ (e + 1)) = θ) (a : R) (haf : pw K a ((k + 1) ^ (e + 1)) = a) :
    (∃ c : R, pw K c ((k + 1) ^ (e + 1)) = c ∧ sub K (pw K c (k + 1)) c = a) ↔ trc K k a (e + 1) = K.zero :=
  ⟨fun ⟨c, hcf, h⟩ => by rw [← h]; exact LibTraceAS.trc_as_zero K k hp hc c (e + 1) hcf,
   fun h0 =>
    match LibTraceNonzero.trace_nonzero K k hp hc hK h10 k' hk e L hd hL with
    | ⟨θ, hθ, hn⟩ =>
      match hinv _ hn with
      | ⟨v, hv⟩ => by
        have hθf := hfix θ hθ
        have hvp : pw K v (k + 1) = v :=
          LibFixPowInv.fix_inv K (k + 1) _ v (LibTraceFp.trc_fixed K k hp hc θ (e + 1) hθf) hv
        have hS : LibConjSum.conjSum K k (K.mul v θ) (e + 1) = K.one := by
          rw [← LibConjSum.trc_conjSum K k hp hc, LibTraceLinFp.trc_fixed_mul K k v hvp θ (e + 1), ← hv]
          generalize trc K k θ (e + 1) = u; lib_ring
        have hvθ : Fix K k (e + 1) (K.mul v θ) := by
          show pw K (K.mul v θ) ((k + 1) ^ (e + 1)) = K.mul v θ
          rw [LibEuler.mul_pw_r, LibFrobOrbit.fix_iter K (k + 1) v hvp (e + 1), hθf]
        exact ⟨K.neg (bA K k a (K.mul v θ) (e + 1)),
          fix_neg K k hp hc (e + 1) _ (LibTrcFix.bA_fix K k hp hc (e + 1) a _ haf hvθ (e + 1)),
          add_h90_as K k hp hc a (K.mul v θ) (e + 1) h0 hS hvθ⟩⟩

end LibASRootIff

#print axioms LibASRootIff.as_no_root
#print axioms LibASRootIff.as_root_iff
