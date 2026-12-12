/-
  lib/FpSymMore.lean — T46 shared library (G1790–G1794): more on residue symbols at degree-one primes
  (p = k m + 1 prime, k m = ℓE, ℓ = n + 2, w ∈ 𝔽_p of order ℓ, red_w : ℤ[ζ_ℓ] → 𝔽_p).

    fp_sym_all      red_w(α) ≠ 0 ⇒ ∃ j < ℓ, red_w(α)^E = w^j
    fp_sym_conj     red_w(σ_a α)^E = red_(w^a)(α)^E
    fp_neg_one      ℓ odd ⇒ (−1)^E = 1 in 𝔽_p
    fp_sym_mul_int  castZ(ab)^E = castZ(a)^E castZ(b)^E
    fp_sym_zeta     red_w(ζ)^E = 1 ⇔ ℓ ∣ E
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FpSym
import lib.SymExp
import lib.EllPow

namespace LibFpSymMore
open DetChain LibRing LibMod LibZp LibEulerCrit LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibHeckeHom

variable (m n : Nat) (hp : Prime1 (k m)) (E : Nat) (hE : k m = (n + 2) * E)
  (w : ZN (k m)) (hw : pw (znR (k m)) w (n + 2) = (znR (k m)).one)
  (ho : ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) w i ≠ (znR (k m)).one)

include hp hE hw ho in
/-- **Every nonzero residue has a symbol w^j.** -/
theorem fp_sym_all (α : TP Int n) (ha : redP (znR (k m)) n w α ≠ (znR (k m)).zero) :
    ∃ j, j < n + 2 ∧ pw (znR (k m)) (redP (znR (k m)) n w α) E = pw (znR (k m)) w j :=
  LibFieldSym.field_roots (znR (k m)) (zp_noZD (k m) hp) n w hw ho (LibCubicCrit.one_ne_zero' m) _
    (LibEllPow.sym_root_fp m n hp E hE _ ha)

include hp hw ho in
/-- **Galois move.** -/
theorem fp_sym_conj (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (ha0 : 0 < a) (ha : a < n + 2) (α : TP Int n) :
    pw (znR (k m)) (redP (znR (k m)) n w (sig n a α)) E = pw (znR (k m)) (redP (znR (k m)) n (pw (znR (k m)) w a) α) E := by
  rw [red_sig (znR (k m)) (zp_noZD (k m) hp) n hn a b q hab w hw (LibFpSym.w_ne_one m n w ho) (ho a ha0 ha) α]

include hp hE in
/-- **(−1)^E = 1 for odd ℓ.** -/
theorem fp_neg_one (r : Nat) (hr : n + 2 = 2 * r + 1) : pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) E = (znR (k m)).one := by
  let F := znR (k m)
  have h10 : F.one ≠ F.zero := LibCubicCrit.one_ne_zero' m
  have hn : F.neg F.one ≠ F.zero := fun h => h10 (by rw [show F.one = F.neg (F.neg F.one) by lib_ring, h]; lib_ring)
  have e := LibEulerEll.pow_ell_crit n m hp E hE _ hn
  rwa [hr, LibSymExp.pw_neg_one_odd] at e

theorem fp_sym_mul_int (a b : Int) :
    pw (znR (k m)) (castZ (znR (k m)) (LibInt.intR.mul a b)) E
      = (znR (k m)).mul (pw (znR (k m)) (castZ (znR (k m)) a) E) (pw (znR (k m)) (castZ (znR (k m)) b) E) := by
  rw [(castZ_hom (znR (k m))).2.2.2, LibEuler.mul_pw_r]

include hw ho in
/-- **ζ has trivial symbol ⇔ ℓ ∣ E.** -/
theorem fp_sym_zeta (hn : 1 ≤ n) :
    pw (znR (k m)) (redP (znR (k m)) n w (tt LibInt.intR n)) E = (znR (k m)).one ↔ ∃ c, E = (n + 2) * c := by
  rw [show redP (znR (k m)) n w (tt LibInt.intR n) = w from
    LibVandEval.evq_t LibInt.intR (znR (k m)) (castZ (znR (k m))) (castZ_hom (znR (k m))) n hn w]
  exact LibSymExp.zeta_triv (znR (k m)) n w hw ho E

end LibFpSymMore

#print axioms LibFpSymMore.fp_sym_all
#print axioms LibFpSymMore.fp_sym_conj
#print axioms LibFpSymMore.fp_neg_one
#print axioms LibFpSymMore.fp_sym_mul_int
#print axioms LibFpSymMore.fp_sym_zeta
