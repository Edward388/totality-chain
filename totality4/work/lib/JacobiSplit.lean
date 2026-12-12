/-
  lib/JacobiSplit.lean — T46 shared library (G1680, G1681, G1682): for a prime p ≡ 1 (mod ℓ) (ℓ = n + 2 prime ≠ p, n ≥ 1)
  there is a Jacobi sum J ∈ ℤ[ζ_ℓ] with J·σ_{−1}J = p, N(J) = ±p^((ℓ−1)/2), J ≡ −1 (mod 1 − ζ); J and σ_{−1}J are
  not units, so p is not irreducible in ℤ[ζ_ℓ].

    pw_ofNat      (ofNat p)^j = ofNat (p^j)
    pow_two_le    2 ≤ p, 1 ≤ j ⇒ 2 ≤ p^j
    big_not_unit  N(A) = ±P with 2 ≤ P ⇒ A is not a unit
    jacobi_exist  ∃ J: J·σ_{−1}J = p, N(J) = ±p^j (ℓ − 1 = 2j), J = −1 + (1 − ζ)B
    split_reducible  p = J·J′ with J, J′ non-units
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiFull
import lib.JacobiEps
import lib.PrimGen
import lib.FpPrimRoot

namespace LibJacobiSplit
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibMod LibEulerCrit
  LibZp LibOrd LibLegSum LibGaussJacobi LibIndChar

theorem pw_ofNat (p : Nat) : ∀ j, pw LibInt.intR (Int.ofNat p) j = Int.ofNat (p ^ j)
  | 0 => rfl
  | j + 1 => by
    show LibInt.intR.mul (pw LibInt.intR (Int.ofNat p) j) (Int.ofNat p) = Int.ofNat (p ^ j * p)
    rw [pw_ofNat p j]; rfl

theorem pow_ge_one (p : Nat) (hp : 1 ≤ p) : ∀ j, 1 ≤ p ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => by show 1 ≤ p ^ j * p; exact Nat.mul_le_mul (pow_ge_one p hp j) hp

theorem pow_two_le (p : Nat) (hp : 2 ≤ p) (j : Nat) (hj : 1 ≤ j) : 2 ≤ p ^ j := by
  cases j with
  | zero => exact absurd hj (Nat.not_succ_le_zero 0)
  | succ j' =>
    show 2 ≤ p ^ j' * p
    exact Nat.le_trans hp (by
      have := Nat.mul_le_mul (pow_ge_one p (Nat.le_trans (Nat.le_succ 1) hp) j') (Nat.le_refl p)
      rw [Nat.one_mul] at this; exact this)

theorem big_not_unit (n : Nat) (hn : 1 ≤ n) (A : TP Int n) (P : Nat) (hP : 2 ≤ P)
    (hA : nP n A = Int.ofNat P ∨ nP n A = LibInt.intR.neg (Int.ofNat P)) :
    ¬ ∃ B : TP Int n, (phiR n).mul A B = (phiR n).one := fun ⟨B, hB⟩ => by
  obtain ⟨P', hP'⟩ : ∃ P', P = P' + 2 := match P, hP with
    | 0, h => absurd h (Nat.not_succ_le_zero 1)
    | 1, h => absurd h (Nat.not_succ_le_self 1)
    | P' + 2, _ => ⟨P', rfl⟩
  rw [hP'] at hA
  cases nP_unit n hn A B hB with
  | inl h1 =>
    cases hA with
    | inl e => rw [h1] at e; exact absurd (Int.ofNat.inj e) (fun h => Nat.noConfusion (Nat.succ.inj h))
    | inr e => rw [h1] at e; exact Int.noConfusion e
  | inr h1 =>
    cases hA with
    | inl e => rw [h1] at e; exact Int.noConfusion e
    | inr e =>
      rw [h1] at e
      have e2 : (1 : Int) = Int.ofNat (P' + 2) := by
        have := congrArg LibInt.intR.neg e
        show (1 : Int) = _
        rw [show LibInt.intR.neg (LibInt.intR.neg (Int.ofNat (P' + 2))) = Int.ofNat (P' + 2) by lib_ring] at this
        exact (show (1 : Int) = LibInt.intR.neg (-1) from rfl).trans this
      exact absurd (Int.ofNat.inj e2) (fun h => Nat.noConfusion (Nat.succ.inj h.symm))

variable (n m : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (hp : Prime1 (k m)) (hne : k m + 1 ≠ n + 2)
  (M : Nat) (hM : k m = (n + 2) * M)

include hn hl hp hne hM in
/-- **A Jacobi sum above p.** -/
theorem jacobi_exist : ∃ J : TP Int n,
    (phiR n).mul J (sig n (n + 1) J) = mono LibInt.intR n 0 (Int.ofNat (k m + 1)) ∧
    (∃ j, n + 1 = 2 * j ∧ (nP n J = Int.ofNat ((k m + 1) ^ j) ∨ nP n J = LibInt.intR.neg (Int.ofNat ((k m + 1) ^ j)))) ∧
    (∃ B : TP Int n, J = (phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul (LibNormOneMinus.oneSubT n) B)) := by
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
  refine ⟨_, hr, ?_, ?_⟩
  · obtain ⟨j, hj, hN⟩ := LibJacobiFull.jacobi_full n m hn hl hp M hM g hg ho hgen hne 1 1 (Nat.succ_pos 0)
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.succ_pos 0)) h2) (Nat.succ_pos 0) (Nat.lt_trans (Nat.succ_lt_succ (Nat.succ_pos 0)) h2)
      0 2 (by lib_nat) (Nat.succ_pos 1) h2
    rw [pw_ofNat] at hN
    exact ⟨j, hj, hN⟩
  · obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
    exact LibJacobiEps.jacobi_eps n hn G hpG m (chiA n m 1 g) (chiA n m 1 g)
      (fun y => 1 * LibDLog.dlog (znR (k m)) g (k m) y) (fun y => 1 * LibDLog.dlog (znR (k m)) g (k m) y)
      hca.zero hca.zero (fun x hx => chiA_val n m 1 g x hx) (fun x hx => chiA_val n m 1 g x hx) M hM

include hn hl hp hne hM in
/-- **p ≡ 1 (mod ℓ) is a product of two non-units in ℤ[ζ_ℓ].** -/
theorem split_reducible : ∃ A B : TP Int n, (phiR n).mul A B = mono LibInt.intR n 0 (Int.ofNat (k m + 1)) ∧
    (¬ ∃ C : TP Int n, (phiR n).mul A C = (phiR n).one) ∧ (¬ ∃ C : TP Int n, (phiR n).mul B C = (phiR n).one) := by
  obtain ⟨J, hJ, ⟨j, hj, hN⟩, _⟩ := jacobi_exist n m hn hl hp hne M hM
  have hj1 : 1 ≤ j := by
    cases j with
    | zero => exact Nat.noConfusion (hj.trans (rfl : 2 * 0 = 0))
    | succ j' => exact Nat.succ_le_succ (Nat.zero_le j')
  have hP : 2 ≤ (k m + 1) ^ j := pow_two_le _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) j hj1
  refine ⟨J, sig n (n + 1) J, hJ, big_not_unit n hn J _ hP hN, big_not_unit n hn _ _ hP ?_⟩
  rw [LibNormGal.norm_gal n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n)]; exact hN

end LibJacobiSplit

#print axioms LibJacobiSplit.pw_ofNat
#print axioms LibJacobiSplit.pow_ge_one
#print axioms LibJacobiSplit.pow_two_le
#print axioms LibJacobiSplit.big_not_unit
#print axioms LibJacobiSplit.jacobi_exist
#print axioms LibJacobiSplit.split_reducible
