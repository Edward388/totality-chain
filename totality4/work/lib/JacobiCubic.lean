/-
  lib/JacobiCubic.lean — T46 shared library (G1708, G1709): traces of Jacobi sums and the cubic case
  (p = k m + 1 prime, ℓ = n + 2 prime ≠ p with ℓ ∣ p − 1, n ≥ 1, π = 1 − ζ).

    trP_zero, trP_neg
    trace_mod     α = −1 + πB ⇒ Tr(α) ≡ 1 (mod ℓ)
    split_primary ∃ J: J·σ_{−1}J = p and J ≡ −1 (mod π²)
    cubic_primary ℓ = 3: p ≡ 1 (mod 3) ⇒ p = J·J̄ with J ≡ −1 (mod 3) in ℤ[ζ_3]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiNegOne
import lib.JacobiSplit
import lib.TrPi

namespace LibJacobiCubic
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibMod LibEulerCrit
  LibZp LibOrd LibLegSum LibGaussJacobi LibIndChar LibPrimaryMul

theorem trP_zero (n : Nat) : LibTracePhi.trP n (phiR n).zero = 0 := by
  have e := LibTracePhi.trP_add n (phiR n).zero (phiR n).zero
  rw [show (phiR n).add (phiR n).zero (phiR n).zero = (phiR n).zero by lib_ring] at e
  have e2 := congrArg (fun u => LibInt.intR.add u (LibInt.intR.neg (LibTracePhi.trP n (phiR n).zero))) e
  rw [show LibInt.intR.add (LibTracePhi.trP n (phiR n).zero) (LibInt.intR.neg (LibTracePhi.trP n (phiR n).zero)) = LibInt.intR.zero by
    generalize LibTracePhi.trP n (phiR n).zero = u; lib_ring] at e2
  rw [show LibInt.intR.add (LibInt.intR.add (LibTracePhi.trP n (phiR n).zero) (LibTracePhi.trP n (phiR n).zero))
      (LibInt.intR.neg (LibTracePhi.trP n (phiR n).zero)) = LibTracePhi.trP n (phiR n).zero by
    generalize LibTracePhi.trP n (phiR n).zero = u; lib_ring] at e2
  exact e2.symm

theorem trP_neg (n : Nat) (A : TP Int n) : LibTracePhi.trP n ((phiR n).neg A) = LibInt.intR.neg (LibTracePhi.trP n A) := by
  have e := LibTracePhi.trP_add n A ((phiR n).neg A)
  rw [show (phiR n).add A ((phiR n).neg A) = (phiR n).zero by lib_ring, trP_zero] at e
  have : LibTracePhi.trP n ((phiR n).neg A)
      = LibInt.intR.add (LibInt.intR.add (LibTracePhi.trP n A) (LibTracePhi.trP n ((phiR n).neg A))) (LibInt.intR.neg (LibTracePhi.trP n A)) := by
    generalize LibTracePhi.trP n A = u; generalize LibTracePhi.trP n ((phiR n).neg A) = v; lib_ring
  rw [this, ← e]; show LibInt.intR.add LibInt.intR.zero _ = _; generalize LibTracePhi.trP n A = u; lib_ring

/-- **α ≡ −1 (mod π) ⇒ Tr α ≡ 1 (mod ℓ).** -/
theorem trace_mod (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (α B : TP Int n)
    (hB : α = (phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul (LibNormOneMinus.oneSubT n) B)) :
    ∃ q : Int, LibInt.intR.add (LibTracePhi.trP n α) (LibInt.intR.neg LibInt.intR.one) = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  obtain ⟨c, hc⟩ := LibTrPi.tr_pi n hn hl B
  refine ⟨LibInt.intR.add c (LibInt.intR.neg LibInt.intR.one), ?_⟩
  rw [hB, LibTracePhi.trP_add, trP_neg, LibTracePhi.trP_one n hn, hc]
  show LibInt.intR.add (LibInt.intR.add (LibInt.intR.neg (LibInt.intR.add (Int.ofNat n) LibInt.intR.one))
      (LibInt.intR.mul c (LibInt.intR.add (Int.ofNat n) (LibInt.intR.add LibInt.intR.one LibInt.intR.one)))) (LibInt.intR.neg LibInt.intR.one)
    = LibInt.intR.mul (LibInt.intR.add c (LibInt.intR.neg LibInt.intR.one)) (LibInt.intR.add (Int.ofNat n) (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
  generalize Int.ofNat n = N; lib_ring

variable (n m : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (hp : Prime1 (k m)) (hne : k m + 1 ≠ n + 2)
  (M : Nat) (hM : k m = (n + 2) * M)

include hn hl hp hne hM in
/-- **p = J·σ_{−1}J with J ≡ −1 (mod π²).** -/
theorem split_primary : ∃ J : TP Int n,
    (phiR n).mul J (sig n (n + 1) J) = mono LibInt.intR n 0 (Int.ofNat (k m + 1)) ∧ Prim n J (LibInt.intR.neg LibInt.intR.one) := by
  obtain ⟨g, hg, ho⟩ := LibFpPrimRoot.prim_root_Fp m hp
  have hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x := fun x hx =>
    LibPrimGen.gen_all (znR (k m)) (zp_noZD (k m) hp) hg ho (LibFpPrimRoot.unitsZ m)
      (LibFpPrimRoot.len_unitsZ m) (fun y hy => LibFpPrimRoot.mem_unitsZ m hy) x hx
  have h2 : 2 < n + 2 := Nat.add_lt_add_right hn 2
  have hs := sig_hom n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n)
  have hca := chiA_isChar n m hn hp M hM g hg ho hgen 1
  have sa := LibJacobiFull.chiA_sum n m hn hl hp M hM g hg ho hgen 1 0 1 (by lib_nat) (Nat.succ_pos 0) (Nat.lt_trans (Nat.succ_lt_succ (Nat.succ_pos 0)) h2)
  have s11 : sum (toSemi (phiR n)) (fun x => (phiR n).mul (chiA n m 1 g x) (chiA n m 1 g x)) (allZN m) = (phiR n).zero :=
    (sum_ext (toSemi (phiR n)) _ _ (fun x => LibJacobiFull.chiA_mul n m 1 1 g x) _).trans
      (LibJacobiFull.chiA_sum n m hn hl hp M hM g hg ho hgen 2 0 2 (by lib_nat) (Nat.succ_pos 1) h2)
  have sig0 : ∀ (f : ZN (k m) → TP Int n), sum (toSemi (phiR n)) f (allZN m) = (phiR n).zero →
      sum (toSemi (phiR n)) (fun x => sig n (n + 1) (f x)) (allZN m) = (phiR n).zero := fun f hf => by
    rw [← LibNormHom.hom_sum (phiR n) (phiR n) _ hs, hf]; exact hs.1
  have iχ : ∀ x, x ≠ (znR (k m)).zero → (phiR n).mul (chiA n m 1 g x) (sig n (n + 1) (chiA n m 1 g x)) = (phiR n).one :=
    fun x hx => LibCharPhi.char_conj n hn _ (fun y => 1 * LibDLog.dlog (znR (k m)) g (k m) y) x (chiA_val n m 1 g x hx)
  have hmulσ : ∀ x y, sig n (n + 1) (chiA n m 1 g ((znR (k m)).mul x y))
      = (phiR n).mul (sig n (n + 1) (chiA n m 1 g x)) (sig n (n + 1) (chiA n m 1 g y)) := fun x y => by
    rw [hca.mul, hs.2.2.2]
  have hr := LibJacobiPhi.jacobi_phi n hn hl m hp hne (chiA n m 1 g) (fun x => sig n (n + 1) (chiA n m 1 g x))
    (chiA n m 1 g) (fun x => sig n (n + 1) (chiA n m 1 g x)) hca.mul hmulσ hca.mul hmulσ hca.zero
    (by show sig n (n + 1) (chiA n m 1 g _) = _; rw [hca.zero, hs.1]) hca.zero iχ iχ (sig0 _ sa) (sig0 _ sa) s11
    ((sum_ext (toSemi (phiR n)) _ _ (fun x => (hs.2.2.2 _ _).symm) _).trans (sig0 _ s11))
  rw [LibNormJacobi.J_conj n hn m, LibJacobiPhi.sum_one_len, LibJac.len_allZN, LibValOneMinus.castN_phi] at hr
  exact ⟨_, hr, LibJacobiNegOne.jacobi_neg_one n m hn hl hp M hM g hg ho hgen 1 1⟩

omit hn hne hM in
/-- **ℓ = 3: p ≡ 1 (mod 3) ⇒ p = J·J̄ with J ≡ −1 (mod 3) in ℤ[ζ_3].** -/
theorem cubic_primary (hl3 : LibPrimePow.Prime 3) (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) (M : Nat) (hM : k m = 3 * M) :
    ∃ J : TP Int 1, (phiR 1).mul J (sig 1 2 J) = mono LibInt.intR 1 0 (Int.ofNat (k m + 1)) ∧
      ∃ R : TP Int 1, J = (phiR 1).add (mono LibInt.intR 1 0 (LibInt.intR.neg LibInt.intR.one)) ((phiR 1).mul (mono LibInt.intR 1 0 (Int.ofNat 3)) R) := by
  obtain ⟨J, hJ, R, hR⟩ := split_primary 1 m (Nat.le_refl 1) hl3 hp hne M hM
  obtain ⟨u, v, huv, hu⟩ := LibEllFactor.ell_factor 1 (Nat.le_refl 1) hl3
  refine ⟨J, hJ, (phiR 1).mul v R, ?_⟩
  rw [hR, show (phiR 1).mul ((phiR 1).mul (LibNormOneMinus.oneSubT 1) (LibNormOneMinus.oneSubT 1)) R
      = (phiR 1).mul ((phiR 1).mul ((phiR 1).mul (pw (phiR 1) (LibNormOneMinus.oneSubT 1) 2) u) v) R by
    rw [show (phiR 1).mul ((phiR 1).mul (pw (phiR 1) (LibNormOneMinus.oneSubT 1) 2) u) v
        = (phiR 1).mul (pw (phiR 1) (LibNormOneMinus.oneSubT 1) 2) ((phiR 1).mul u v) by lib_ring, huv]
    show _ = (phiR 1).mul ((phiR 1).mul ((phiR 1).mul ((phiR 1).mul (phiR 1).one (LibNormOneMinus.oneSubT 1)) (LibNormOneMinus.oneSubT 1)) (phiR 1).one) R
    generalize LibNormOneMinus.oneSubT 1 = P; lib_ring, ← hu]
  generalize mono LibInt.intR 1 0 (Int.ofNat 3) = T; lib_ring

end LibJacobiCubic

#print axioms LibJacobiCubic.trP_zero
#print axioms LibJacobiCubic.trP_neg
#print axioms LibJacobiCubic.trace_mod
#print axioms LibJacobiCubic.split_primary
#print axioms LibJacobiCubic.cubic_primary
