/-
  lib/FpSym.lean — T46 shared library (G1785–G1789): residue symbols at degree-one primes of ℤ[ζ_ℓ]
  (p = k m + 1 prime, k m = ℓE, ℓ = n + 2, reduction ℤ[ζ_ℓ] → 𝔽_p).

    fp_mu_ell      𝔽_p has w of order ℓ
    fp_red_hom     red_w : ℤ[ζ_ℓ] → 𝔽_p is a ring map
    fp_sym_int     red_w(a)^E = 1 ⇔ a is an ℓ-th power mod p   (castZ a ≠ 0)
    sig_one        σ_(1+qℓ) = id
    fp_sym_frob    red_w(σ_p α) = red_w(α)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymFrob
import lib.SymSurj
import lib.EulerEll
import lib.FFInst
import lib.TraceGal

namespace LibFpSym
open DetChain LibRing LibMod LibZp LibEulerCrit LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibHeckeHom

variable (m n : Nat) (hp : Prime1 (k m)) (E : Nat) (hE : k m = (n + 2) * E)

include hp hE in
/-- **𝔽_p contains an element of order ℓ.** -/
theorem fp_mu_ell : ∃ w : ZN (k m), pw (znR (k m)) w (n + 2) = (znR (k m)).one ∧
    ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) w i ≠ (znR (k m)).one := by
  obtain ⟨g, _, ho⟩ := LibFpPrimRoot.prim_root_Fp m hp
  have hE0 : 0 < E := by
    cases E with
    | zero => exact Nat.noConfusion (hE : k m = 0)
    | succ e => exact Nat.succ_pos e
  refine ⟨pw (znR (k m)) g E, ?_, fun i hi hil e => ?_⟩
  · rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hE]; exact (LibPrimRoot.pw_eq _ g _).symm.trans ho.2.1
  · rw [← LibEuler.pw_mul_r] at e
    have hlt : E * i < k m := by
      rw [hE, Nat.mul_comm E i, Nat.mul_comm (n + 2) E, Nat.mul_comm E (n + 2)]
      exact LibEulerEll.lt_mul_r i (n + 2) hil E hE0
    have hpos : 0 < E * i := by
      cases i with
      | zero => exact absurd hi (Nat.lt_irrefl 0)
      | succ i' => exact Nat.lt_of_lt_of_le hE0 (Nat.le_add_left E (E * i'))
    exact ho.2.2 _ hpos hlt ((LibPrimRoot.pw_eq _ g _).trans e)

theorem w_ne_one (w : ZN (k m)) (ho : ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) w i ≠ (znR (k m)).one) :
    w ≠ (znR (k m)).one := fun e => ho 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos n)) (by
  show (znR (k m)).mul (znR (k m)).one w = _; rw [e]; lib_ring)

include hp in
/-- **The reduction ℤ[ζ_ℓ] → 𝔽_p.** -/
theorem fp_red_hom (w : ZN (k m)) (hw : pw (znR (k m)) w (n + 2) = (znR (k m)).one)
    (ho : ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) w i ≠ (znR (k m)).one) :
    IsHom (phiR n) (znR (k m)) (redP (znR (k m)) n w) :=
  redP_hom (znR (k m)) (zp_noZD (k m) hp) n w hw (w_ne_one m n w ho)

include hp hE in
/-- **Integers: trivial symbol ⇔ ℓ-th power mod p.** -/
theorem fp_sym_int (w : ZN (k m)) (a : Int) (ha : castZ (znR (k m)) a ≠ (znR (k m)).zero) :
    pw (znR (k m)) (redP (znR (k m)) n w (mono LibInt.intR n 0 a)) E = (znR (k m)).one ↔
      ∃ y, castZ (znR (k m)) a = pw (znR (k m)) y (n + 2) := by
  rw [show redP (znR (k m)) n w (mono LibInt.intR n 0 a) = castZ (znR (k m)) a from
    LibNormDivP.evq_mono LibInt.intR (znR (k m)) n (castZ (znR (k m))) (castZ_hom (znR (k m))) w a]
  exact ⟨LibEulerEll.crit_pow_ell n m hp E hE _ ha, fun ⟨y, hy⟩ => by
    have hy0 : y ≠ (znR (k m)).zero := fun h => ha (by
      rw [hy, h]; show (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero (n + 1)) (znR (k m)).zero = _
      generalize pw (znR (k m)) (znR (k m)).zero (n + 1) = u; lib_ring)
    rw [hy]; exact LibEulerEll.pow_ell_crit n m hp E hE y hy0⟩

/-- **σ_(1+qℓ) is the identity.** -/
theorem sig_one (hn : 1 ≤ n) (q : Nat) (α : TP Int n) : sig n (1 + q * (n + 2)) α = α := by
  have hab : (1 + q * (n + 2)) * 1 = 1 + q * (n + 2) := Nat.mul_one _
  refine LibFrobCyc.hom_ext LibInt.intR (phiR n) n (phig n) (phig_supp n) hn (sig n (1 + q * (n + 2))) (fun A => A)
    (sig_hom n hn _ 1 q hab) ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun c => ?_) ?_ α
  · show sig n _ (mono LibInt.intR n 0 c) = mono LibInt.intR n 0 c
    rw [sig_c]; exact LibTraceGal.castZ_phi n c
  · show sig n _ (tt LibInt.intR n) = tt LibInt.intR n
    rw [sig_t n hn, show 1 + q * (n + 2) = q * (n + 2) + 1 by lib_nat, LibRatSym.zeta_pow_mod n hn q 1]
    show (phiR n).mul (phiR n).one (tt LibInt.intR n) = _; lib_ring

include hp hE in
/-- **Frobenius is trivial at degree-one primes.** -/
theorem fp_sym_frob (hn : 1 ≤ n) (w : ZN (k m)) (hw : pw (znR (k m)) w (n + 2) = (znR (k m)).one)
    (ho : ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) w i ≠ (znR (k m)).one) (α : TP Int n) :
    redP (znR (k m)) n w (sig n (k m + 1) α) = redP (znR (k m)) n w α := by
  rw [LibSymFrob.frob_redP (znR (k m)) (zp_noZD (k m) hp) n hn (k m) hp (LibFFInst.castN_p_zero m) 1 E
    (by rw [Nat.mul_one, hE]; lib_nat) w hw (w_ne_one m n w ho) α]
  exact LibFermat.fermat (k m) hp _

end LibFpSym

#print axioms LibFpSym.fp_mu_ell
#print axioms LibFpSym.w_ne_one
#print axioms LibFpSym.fp_red_hom
#print axioms LibFpSym.fp_sym_int
#print axioms LibFpSym.sig_one
#print axioms LibFpSym.fp_sym_frob
