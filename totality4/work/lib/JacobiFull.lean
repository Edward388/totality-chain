/-
  lib/JacobiFull.lean — T46 shared library (G1679): unconditional norm of Jacobi sums of characters of order ℓ:
  p = k m + 1 prime with ℓ ∣ p − 1 (ℓ = n + 2 prime ≠ p, n ≥ 1), g a generator of 𝔽_p^×, χ_a(x) = ζ^(a·log_g x),
  0 < a, b < ℓ, ℓ ∤ a + b  ⇒  N(J(χ_a, χ_b)) = ±p^((ℓ−1)/2).

    tpow_ne_one'  a = qℓ + r, 0 < r < ℓ ⇒ ζ^a ≠ 1
    chiA_mul      χ_a(x)·χ_b(x) = χ_(a+b)(x)
    chiA_sum      Σ_x χ_a(x) = 0 when ℓ ∤ a
    jacobi_full   N(J(χ_a, χ_b)) = ±p^j, ℓ − 1 = 2j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormJacobi
import lib.IndChar
import lib.CharPhi

namespace LibJacobiFull
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibMod LibEulerCrit
  LibZp LibOrd LibLegSum LibGaussJacobi LibIndChar

variable (n m : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

include hn hl in
theorem tpow_ne_one' (a q r : Nat) (ha : a = q * (n + 2) + r) (hr0 : 0 < r) (hr : r < n + 2) :
    pw (phiR n) (tt LibInt.intR n) a ≠ (phiR n).one := fun h => by
  have e1 := LibTracePow.trP_tpow n hn hl a q r ha hr0 hr
  rw [h, LibTracePhi.trP_one n hn] at e1
  exact Int.noConfusion e1

theorem chiA_mul (a b : Nat) (g x : ZN (k m)) :
    (phiR n).mul (chiA n m a g x) (chiA n m b g x) = chiA n m (a + b) g x := by
  cases decZN (k m) x (znR (k m)).zero with
  | isTrue hx => rw [hx, chiA_zero, chiA_zero, chiA_zero]; lib_ring
  | isFalse hx =>
    rw [chiA_nz n m a g x hx, chiA_nz n m b g x hx, chiA_nz n m (a + b) g x hx]
    show (phiR n).mul (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) a) _) (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) b) _)
      = pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (a + b)) _
    rw [← LibLucasDbl.mul_pw' (phiR n), LibChebPow.pw_add (phiR n)]

variable (hp : Prime1 (k m)) (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (hg : g ≠ (znR (k m)).zero) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hn hl hp hM hg ho hgen in
theorem chiA_sum (a q r : Nat) (ha : a = q * (n + 2) + r) (hr0 : 0 < r) (hr : r < n + 2) :
    sum (toSemi (phiR n)) (chiA n m a g) (allZN m) = (phiR n).zero := by
  have h1 : 1 < k m := show 1 < 2 * (m + 1) from Nat.succ_lt_succ (Nat.succ_pos (2 * m))
  refine LibCharPhi.char_sum_phi n hn hl m hp _ (chiA_isChar n m hn hp M hM g hg ho hgen a) g hg ?_
  rw [chiA_gen n m hp g hg ho hgen a h1]
  exact tpow_ne_one' n hn hl a q r ha hr0 hr

include hn hl hp hM hg ho hgen in
/-- **N(J(χ_a, χ_b)) = ±p^((ℓ−1)/2).** -/
theorem jacobi_full (hne : k m + 1 ≠ n + 2) (a b : Nat) (ha0 : 0 < a) (ha : a < n + 2) (hb0 : 0 < b) (hb : b < n + 2)
    (q r : Nat) (hab : a + b = q * (n + 2) + r) (hr0 : 0 < r) (hr : r < n + 2) :
    ∃ j, n + 1 = 2 * j ∧
      (nP n (J (znR (k m)) (phiR n) (allZN m) (chiA n m a g) (chiA n m b g)) = pw LibInt.intR (Int.ofNat (k m + 1)) j ∨
       nP n (J (znR (k m)) (phiR n) (allZN m) (chiA n m a g) (chiA n m b g)) = LibInt.intR.neg (pw LibInt.intR (Int.ofNat (k m + 1)) j)) := by
  obtain ⟨j, hj⟩ := LibFrobEll.prime_odd n hn hl
  have hj' : n + 1 = 2 * j := Nat.succ.inj hj
  refine ⟨j, hj', ?_⟩
  have hs := sig_hom n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n)
  have hca := chiA_isChar n m hn hp M hM g hg ho hgen a
  have hcb := chiA_isChar n m hn hp M hM g hg ho hgen b
  have sa := chiA_sum n m hn hl hp M hM g hg ho hgen a 0 a (by lib_nat) ha0 ha
  have sb := chiA_sum n m hn hl hp M hM g hg ho hgen b 0 b (by lib_nat) hb0 hb
  have sab : sum (toSemi (phiR n)) (fun x => (phiR n).mul (chiA n m a g x) (chiA n m b g x)) (allZN m) = (phiR n).zero :=
    (sum_ext (toSemi (phiR n)) _ _ (fun x => chiA_mul n m a b g x) _).trans (chiA_sum n m hn hl hp M hM g hg ho hgen (a + b) q r hab hr0 hr)
  have sig0 : ∀ (f : ZN (k m) → TP Int n), sum (toSemi (phiR n)) f (allZN m) = (phiR n).zero →
      sum (toSemi (phiR n)) (fun x => sig n (n + 1) (f x)) (allZN m) = (phiR n).zero := fun f hf => by
    rw [← LibNormHom.hom_sum (phiR n) (phiR n) _ hs, hf]; exact hs.1
  refine LibNormJacobi.norm_jacobi n hn hl m hp hne (chiA n m a g) (chiA n m b g) hca.mul hcb.mul hca.zero hcb.zero
    (fun x hx => LibCharPhi.char_conj n hn _ (fun y => a * LibDLog.dlog (znR (k m)) g (k m) y) x (chiA_val n m a g x hx))
    (fun x hx => LibCharPhi.char_conj n hn _ (fun y => b * LibDLog.dlog (znR (k m)) g (k m) y) x (chiA_val n m b g x hx))
    (sig0 _ sa) (sig0 _ sb) sab ?_ j hj'
  refine (sum_ext (toSemi (phiR n)) _ _ (fun x => (hs.2.2.2 _ _).symm) _).trans (sig0 _ sab)

end LibJacobiFull

#print axioms LibJacobiFull.tpow_ne_one'
#print axioms LibJacobiFull.chiA_mul
#print axioms LibJacobiFull.chiA_sum
#print axioms LibJacobiFull.jacobi_full
