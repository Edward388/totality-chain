/-
  lib/FermatCast.lean — T46 shared library (G1502, agent1 Eisenstein congruences): Fermat in a ring of characteristic p.

  K with castN K (k+1) = 0, k + 1 prime (LibZp.Prime1 k):
    castN_frob   (castN d)^(k+1) = castN d                        (every d)
    pw_shift     (castN d)^(j+1+k) = (castN d)^(j+1)
    sig_cong     σ_(j+1+k)(n) = σ_(j+1)(n)    i.e. σ_a ≡ σ_b (mod p) when a ≡ b (mod p − 1), a, b ≥ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Frob
import lib.Fermat
import lib.DivFun

namespace LibFermatCast
open DetChain LibRing LibSum

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem castN_frob : ∀ d, pw K (castN K d) (k + 1) = castN K d
  | 0 => by show K.mul (pw K K.zero k) K.zero = K.zero; generalize pw K K.zero k = z; lib_ring
  | d + 1 => by
    show pw K (K.add K.one (castN K d)) (k + 1) = K.add K.one (castN K d)
    rw [LibFrob.frob_add K k hp hc, LibFermat.pw_one K, castN_frob d]

theorem pw_add_r (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; generalize pw K x a = z; lib_ring
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add_r x a b]
    generalize pw K x a = u; generalize pw K x b = v; lib_ring

include hp hc in
theorem pw_shift (d j : Nat) : pw K (castN K d) (j + 1 + k) = pw K (castN K d) (j + 1) := by
  rw [show j + 1 + k = j + (k + 1) by lib_nat, pw_add_r K _ j (k + 1), castN_frob K k hp hc d]
  rfl

include hp hc in
theorem sig_cong (j n : Nat) : LibDivFun.sig K (j + 1 + k) n = LibDivFun.sig K (j + 1) n := by
  rw [LibDivFun.sig_eq, LibDivFun.sig_eq]
  exact sum_ext (toSemi K) _ _ (fun d => pw_shift K k hp hc d j) _

end LibFermatCast

#print axioms LibFermatCast.castN_frob
#print axioms LibFermatCast.pw_add_r
#print axioms LibFermatCast.pw_shift
#print axioms LibFermatCast.sig_cong
