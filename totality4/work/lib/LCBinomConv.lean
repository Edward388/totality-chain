/-
  lib/LCBinomConv.lean — T46 shared library (G1009): convolutions of binomially weighted finite sequences.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    bw                 bw n y a k = C(n,k) y^k a_k
    bw_support         a ≥ 0 supported exactly on [0,M], L ≤ n, L ≤ M, L ∈ {n, M}
                       ⇒ bw n y a is supported exactly on [0,L]
    bw_conv_lc         the convolution of two such sequences is log-concave
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCProd
import lib.LCFin

namespace LibLCBinomConv
open DetChain LibRing LibNewton YMChain LibLCHeat LibLCBinom LibLCProd LibLCFin LibLCGeom LibLCSupport

variable {R : Type} (K : CRing R) (O : ORing K)

def bw (n : Nat) (y : R) (a : Nat → R) (k : Nat) : R := K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k)

theorem bw_support (h10 : K.one ≠ K.zero) (y : R) (hy : Pos K O y) (n : Nat) (a : Nat → R) (M : Nat)
    (ha : ∀ k, O.le K.zero (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hpa : ∀ k, k ≤ M → a k ≠ K.zero) (hza : ∀ k, M < k → a k = K.zero)
    (L : Nat) (hLn : L ≤ n) (hLM : L ≤ M) (hL : L = n ∨ L = M) :
    (∀ k, k ≤ L → bw K n y a k ≠ K.zero) ∧ (∀ k, L < k → bw K n y a k = K.zero) := by
  have b := binom_weight_lc K O h10 y hy n a ha hla
  refine ⟨fun k hk => b.2.2.1 k (Nat.le_trans hk hLn) (hpa k (Nat.le_trans hk hLM)), fun k hk => ?_⟩
  cases hL with
  | inl e => exact b.2.1 k (e ▸ hk)
  | inr e =>
    show K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k) = K.zero
    rw [hza k (e ▸ hk)]; lib_ring

/-- **Convolution of binomially weighted finite log-concave sequences is log-concave.** -/
theorem bw_conv_lc (h10 : K.one ≠ K.zero)
    (y : R) (hy : Pos K O y) (n : Nat) (a : Nat → R) (M : Nat)
    (ha : ∀ k, O.le K.zero (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hpa : ∀ k, k ≤ M → a k ≠ K.zero) (hza : ∀ k, M < k → a k = K.zero)
    (L : Nat) (hLn : L ≤ n) (hLM : L ≤ M) (hL : L = n ∨ L = M)
    (y' : R) (hy' : Pos K O y') (n' : Nat) (b : Nat → R) (M' : Nat)
    (hb : ∀ k, O.le K.zero (b k)) (hlb : ∀ k, O.le (K.mul (b k) (b (k + 2))) (K.mul (b (k + 1)) (b (k + 1))))
    (hpb : ∀ k, k ≤ M' → b k ≠ K.zero) (hzb : ∀ k, M' < k → b k = K.zero)
    (L' : Nat) (hLn' : L' ≤ n') (hLM' : L' ≤ M') (hL' : L' = n' ∨ L' = M') (k : Nat) :
    O.le (K.mul (cv K (bw K n' y' b) (bw K n y a) k) (cv K (bw K n' y' b) (bw K n y a) (k + 2)))
      (K.mul (cv K (bw K n' y' b) (bw K n y a) (k + 1)) (cv K (bw K n' y' b) (bw K n y a) (k + 1))) := by
  have wa := binom_weight_lc K O h10 y hy n a ha hla
  have wb := binom_weight_lc K O h10 y' hy' n' b hb hlb
  have sa := bw_support K O h10 y hy n a M ha hla hpa hza L hLn hLM hL
  have sb := bw_support K O h10 y' hy' n' b M' hb hlb hpb hzb L' hLn' hLM' hL'
  exact conv_logconcave_fin K O (bw K n y a) (bw K n' y' b) L L' wa.1 sa.1 sa.2 wa.2.2.2 wb.1 sb.1 sb.2 wb.2.2.2 k

end LibLCBinomConv

#print axioms LibLCBinomConv.bw_support
#print axioms LibLCBinomConv.bw_conv_lc
