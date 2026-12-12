/-
  lib/GaussCongL.lean — T46 shared library (G1864): Gauss's congruence for p ≡ 1 (mod 3).
  For p = 3M + 1 prime, 4p = L² + 27N² with L ≡ 1 (mod 3) and L ≡ −C(2M, M)(−1)^M (mod p).
  Method: J = J(χ₁, χ₁) in ℤ[ζ_3] is primary with J·σ₂J = p (so its trace is L); reducing J + σ₂J at P
  gives red J(χ₁,χ₁) + red J(χ₂,χ₂) = 0 − C(2M, M)(−1)^M (LibJacCong, LibJacTrace).

    split_primary_g  p = J·σ_{−1}J with J = J(χ₁, χ₁) ≡ −1 (mod π²), for a given primitive root g
    cubic_J          ℓ = 3: J(χ₁,χ₁)·σ₂J(χ₁,χ₁) = p and J(χ₁,χ₁) ≡ −1 (mod 3)
    gauss_cong_L     ∃ L N: L ≡ 1 (mod 3), 4p = L² + 27N², L ≡ −C(2M, M)(−1)^M (mod p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacTrace

namespace LibGaussCongL
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibMod LibEulerCrit
  LibZp LibOrd LibLegSum LibGaussJacobi LibIndChar LibPrimaryMul

variable (n m : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (hp : Prime1 (k m)) (hne : k m + 1 ≠ n + 2)
  (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (hg : g ≠ (znR (k m)).zero) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hn hl hp hne hM hg ho hgen in
/-- **p = J·σ_{−1}J with J = J(χ₁, χ₁) ≡ −1 (mod π²).** -/
theorem split_primary_g :
    (phiR n).mul (J (znR (k m)) (phiR n) (allZN m) (chiA n m 1 g) (chiA n m 1 g))
      (sig n (n + 1) (J (znR (k m)) (phiR n) (allZN m) (chiA n m 1 g) (chiA n m 1 g)))
      = mono LibInt.intR n 0 (Int.ofNat (k m + 1)) ∧
    Prim n (J (znR (k m)) (phiR n) (allZN m) (chiA n m 1 g) (chiA n m 1 g)) (LibInt.intR.neg LibInt.intR.one) := by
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
  exact ⟨hr, LibJacobiNegOne.jacobi_neg_one n m hn hl hp M hM g hg ho hgen 1 1⟩

include hp hg ho hgen in
/-- **ℓ = 3: J(χ₁,χ₁)·σ₂J(χ₁,χ₁) = p and J(χ₁,χ₁) ≡ −1 (mod 3).** -/
theorem cubic_J (hM : k m = 3 * M) :
    (phiR 1).mul (J (znR (k m)) (phiR 1) (allZN m) (chiA 1 m 1 g) (chiA 1 m 1 g))
      (sig 1 2 (J (znR (k m)) (phiR 1) (allZN m) (chiA 1 m 1 g) (chiA 1 m 1 g)))
      = mono LibInt.intR 1 0 (Int.ofNat (k m + 1)) ∧
    ∃ R : TP Int 1, J (znR (k m)) (phiR 1) (allZN m) (chiA 1 m 1 g) (chiA 1 m 1 g)
      = (phiR 1).add (mono LibInt.intR 1 0 (LibInt.intR.neg LibInt.intR.one)) ((phiR 1).mul (mono LibInt.intR 1 0 (Int.ofNat 3)) R) := by
  obtain ⟨hJ, R, hR⟩ := split_primary_g 1 m (Nat.le_refl 1) LibPair59.P3 hp (LibGaussFourP.km_ne_two m M hM) M hM g hg ho hgen
  obtain ⟨u, v, huv, hu⟩ := LibEllFactor.ell_factor 1 (Nat.le_refl 1) LibPair59.P3
  refine ⟨hJ, (phiR 1).mul v R, ?_⟩
  rw [hR, show (phiR 1).mul ((phiR 1).mul (LibNormOneMinus.oneSubT 1) (LibNormOneMinus.oneSubT 1)) R
      = (phiR 1).mul ((phiR 1).mul ((phiR 1).mul (pw (phiR 1) (LibNormOneMinus.oneSubT 1) 2) u) v) R by
    rw [show (phiR 1).mul ((phiR 1).mul (pw (phiR 1) (LibNormOneMinus.oneSubT 1) 2) u) v
        = (phiR 1).mul (pw (phiR 1) (LibNormOneMinus.oneSubT 1) 2) ((phiR 1).mul u v) by lib_ring, huv]
    show _ = (phiR 1).mul ((phiR 1).mul ((phiR 1).mul ((phiR 1).mul (phiR 1).one (LibNormOneMinus.oneSubT 1)) (LibNormOneMinus.oneSubT 1)) (phiR 1).one) R
    generalize LibNormOneMinus.oneSubT 1 = P; lib_ring, ← hu]
  generalize mono LibInt.intR 1 0 (Int.ofNat 3) = T; lib_ring

include hp in
/-- **Gauss's congruence: 4p = L² + 27N², L ≡ 1 (mod 3), L ≡ −C(2M, M)(−1)^M (mod p).** -/
theorem gauss_cong_L (hM : k m = 3 * M) :
    ∃ L N : Int, (∃ r : Int, L = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (Int.ofNat 3) r)) ∧
      LibInt.intR.mul (Int.ofNat 4) (Int.ofNat (k m + 1))
        = LibInt.intR.add (LibInt.intR.mul L L) (LibInt.intR.mul (Int.ofNat 27) (LibInt.intR.mul N N)) ∧
      castZ (znR (k m)) L = (znR (k m)).neg ((znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * 2) (M * 1)))
          (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * 1))) := by
  obtain ⟨g, hg, ho⟩ := LibFpPrimRoot.prim_root_Fp m hp
  have hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x := fun x hx =>
    LibPrimGen.gen_all (znR (k m)) (zp_noZD (k m) hp) hg ho (LibFpPrimRoot.unitsZ m)
      (LibFpPrimRoot.len_unitsZ m) (fun y hy => LibFpPrimRoot.mem_unitsZ m hy) x hx
  obtain ⟨hJ, R, hR⟩ := cubic_J m hp M g hg ho hgen hM
  have hw := LibJacRed.w_ord 1 m M hM g ho
  have hred := LibJacTrace.jac_red_conj hp M hM g ho hgen hw.1 (fun e => hw.2 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 1))
    ((show pw (znR (k m)) (pw (znR (k m)) g M) 1 = pw (znR (k m)) g M by
      show (znR (k m)).mul (znR (k m)).one (pw (znR (k m)) g M) = _; generalize pw (znR (k m)) g M = w; lib_ring).trans e))
  have hm := LibNormHom.c0_hom LibInt.intR 1 (phig 1) (phig_supp 1)
  let x0 := LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0))
  let x1 := LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 1)
  have hJx : J (znR (k m)) (phiR 1) (allZN m) (chiA 1 m 1 g) (chiA 1 m 1 g)
      = (phiR 1).add (mono LibInt.intR 1 0 x0) ((phiR 1).mul (mono LibInt.intR 1 0 x1) (tt LibInt.intR 1)) := by
    rw [hR, show mono LibInt.intR 1 0 x0
        = (phiR 1).add (mono LibInt.intR 1 0 (LibInt.intR.neg LibInt.intR.one)) (mono LibInt.intR 1 0 (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0)))
        from hm.2.2.1 _ _,
      show mono LibInt.intR 1 0 (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0))
        = (phiR 1).mul (mono LibInt.intR 1 0 (Int.ofNat 3)) (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0)) from hm.2.2.2 _ _,
      show mono LibInt.intR 1 0 x1
        = (phiR 1).mul (mono LibInt.intR 1 0 (Int.ofNat 3)) (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1)) from hm.2.2.2 _ _]
    conv => lhs; rw [LibGaussFourP.decomp1 R]
    generalize mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0) = A; generalize mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1) = B
    generalize mono LibInt.intR 1 0 (Int.ofNat 3) = C; generalize mono LibInt.intR 1 0 (LibInt.intR.neg LibInt.intR.one) = D
    generalize tt LibInt.intR 1 = T; lib_ring
  have hN : Int.ofNat (k m + 1) = LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul x0 x0) (LibInt.intR.neg (LibInt.intR.mul x0 x1)))
      (LibInt.intR.mul x1 x1) := by
    rw [hJx, LibGaussFourP.eis_norm] at hJ
    exact (LibGaussStar.mono_inj 1 _ _ hJ).symm
  refine ⟨LibInt.intR.add (LibInt.intR.add x0 x0) (LibInt.intR.neg x1), coeff LibInt.intR 1 R 1,
    ⟨LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (Int.ofNat 2) (coeff LibInt.intR 1 R 0)) (LibInt.intR.neg (coeff LibInt.intR 1 R 1)))
      (LibInt.intR.neg LibInt.intR.one), ?_⟩, ?_, ?_⟩
  · show LibInt.intR.add (LibInt.intR.add
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0)))
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0))))
        (LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 1)))
      = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
        (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one LibInt.intR.one) (coeff LibInt.intR 1 R 0))
          (LibInt.intR.neg (coeff LibInt.intR 1 R 1))) (LibInt.intR.neg LibInt.intR.one)))
    generalize coeff LibInt.intR 1 R 0 = a; generalize coeff LibInt.intR 1 R 1 = b; lib_ring
  · rw [hN]
    show LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))) _
      = LibInt.intR.add _ (LibInt.intR.mul (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
        (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
          (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)))) _)
    show LibInt.intR.mul _ (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0)))
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0))))
      (LibInt.intR.neg (LibInt.intR.mul
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0)))
        (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 1)))))
      (LibInt.intR.mul (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 1))
        (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 1))))
      = LibInt.intR.add (LibInt.intR.mul
        (LibInt.intR.add (LibInt.intR.add
          (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0)))
          (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0))))
          (LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 1))))
        (LibInt.intR.add (LibInt.intR.add
          (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0)))
          (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 0))))
          (LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) (coeff LibInt.intR 1 R 1))))) _
    generalize coeff LibInt.intR 1 R 0 = a; generalize coeff LibInt.intR 1 R 1 = b; lib_ring
  · rw [hJx, LibJacTrace.eis_trace] at hred
    rw [← hred]
    exact (LibNormDivP.evq_mono LibInt.intR (znR (k m)) 1 (castZ (znR (k m))) (LibHeckeHom.castZ_hom (znR (k m))) _ _).symm

end LibGaussCongL

#print axioms LibGaussCongL.split_primary_g
#print axioms LibGaussCongL.cubic_J
#print axioms LibGaussCongL.gauss_cong_L
