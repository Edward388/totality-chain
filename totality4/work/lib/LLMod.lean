/-
  lib/LLMod.lean — T46 shared library, cycle 674 (G511, G512): the ring homomorphism ℤ/M → ℤ/q (q ∣ M) and preservation of the Lucas–Lehmer sequence.

    md_dvd     (q'+1) ∣ (M'+1) ⇒ md (q'+1) (md (M'+1) a) = md (q'+1) a
    phi        ZN M' → ZN q', x ↦ x mod (q'+1);  phi_add, phi_mul, phi_neg, phi_one
    phi_ll     phi (s_k in ℤ/M) = s_k in ℤ/q;  ll_red: s_k = 0 in ℤ/M ⇒ s_k = 0 in ℤ/q
  (The element list of G511 is already in lib: LibLegSum.allZN, LibFFInst.mem_allZN, LibJac.len_allZN, LibEulerCrit.decZN.)
  Lean 4 core only, no axioms.
-/
import lib.LLBound

namespace LibLLMod
open DetChain LibRing LibMod LibLucasLehmer LibLucasEuler

variable (M' q' : Nat) (hd : ∃ c, M' + 1 = (q' + 1) * c)

include hd in
theorem md_dvd (a : Nat) : md (q' + 1) (md (M' + 1) a) = md (q' + 1) a := by
  obtain ⟨c, hc⟩ := hd
  have hs := spec (M' + 1) a
  have e : a = md (M' + 1) a + (q' + 1) * (c * dv (M' + 1) a) := by
    have : (q' + 1) * (c * dv (M' + 1) a) = (M' + 1) * dv (M' + 1) a := by rw [hc]; lib_nat
    rw [this]; exact hs.trans (by lib_nat)
  conv => rhs; rw [e]
  rw [md_add_mul (pos q')]

def phi (x : ZN M') : ZN q' := mk q' x.val

include hd in
theorem phi_add (x y : ZN M') : phi M' q' ((znR M').add x y) = (znR q').add (phi M' q' x) (phi M' q' y) := ext q' (by
  show md (q' + 1) (md (M' + 1) (x.val + y.val)) = md (q' + 1) (md (q' + 1) x.val + md (q' + 1) y.val)
  rw [md_dvd M' q' hd, ← md_add (pos q')])

include hd in
theorem phi_mul (x y : ZN M') : phi M' q' ((znR M').mul x y) = (znR q').mul (phi M' q' x) (phi M' q' y) := ext q' (by
  show md (q' + 1) (md (M' + 1) (x.val * y.val)) = md (q' + 1) (md (q' + 1) x.val * md (q' + 1) y.val)
  rw [md_dvd M' q' hd, ← md_mul (pos q')])

include hd in
theorem phi_neg (x : ZN M') : phi M' q' ((znR M').neg x) = (znR q').neg (phi M' q' x) := ext q' (by
  show md (q' + 1) (md (M' + 1) (M' * x.val)) = md (q' + 1) (q' * md (q' + 1) x.val)
  rw [md_dvd M' q' hd, md_mul_r (pos q')]
  obtain ⟨c, hc⟩ := hd
  generalize x.val = v
  have e1 : md (q' + 1) (M' * v) = md (q' + 1) (M' * v + (q' + 1) * v) := (md_add_mul (pos q') _ _).symm
  have e2 : M' * v + (q' + 1) * v = q' * v + (q' + 1) * (c * v) := by
    have : (q' + 1) * (c * v) = (M' + 1) * v := by rw [hc]; lib_nat
    rw [this]; lib_nat
  rw [e1, e2, md_add_mul (pos q')])

include hd in
theorem phi_one : phi M' q' (znR M').one = (znR q').one := ext q' (by
  show md (q' + 1) (md (M' + 1) 1) = md (q' + 1) 1
  rw [md_dvd M' q' hd])

include hd in
theorem phi_zero : phi M' q' (znR M').zero = (znR q').zero := ext q' (by
  show md (q' + 1) (md (M' + 1) 0) = md (q' + 1) 0
  rw [md_dvd M' q' hd])

include hd in
theorem phi_ll : ∀ k, phi M' q' (ll (znR M') (four (znR M')) k) = ll (znR q') (four (znR q')) k
  | 0 => by
    show phi M' q' ((znR M').add ((znR M').add (znR M').one (znR M').one) ((znR M').add (znR M').one (znR M').one)) = _
    rw [phi_add M' q' hd, phi_add M' q' hd, phi_one M' q' hd]; rfl
  | k + 1 => by
    show phi M' q' ((znR M').add ((znR M').mul (ll (znR M') (four (znR M')) k) (ll (znR M') (four (znR M')) k))
      ((znR M').neg ((znR M').add (znR M').one (znR M').one))) = _
    rw [phi_add M' q' hd, phi_mul M' q' hd, phi_neg M' q' hd, phi_add M' q' hd, phi_one M' q' hd, phi_ll k]; rfl

include hd in
theorem ll_red (k : Nat) (h0 : ll (znR M') (four (znR M')) k = (znR M').zero) : ll (znR q') (four (znR q')) k = (znR q').zero := by
  rw [← phi_ll M' q' hd k, h0, phi_zero M' q' hd]

end LibLLMod

#print axioms LibLLMod.md_dvd
#print axioms LibLLMod.phi_neg
#print axioms LibLLMod.ll_red

#print axioms LibLLMod.phi_add
#print axioms LibLLMod.phi_mul
#print axioms LibLLMod.phi_one
#print axioms LibLLMod.phi_zero
#print axioms LibLLMod.phi_ll
