/-
  lib/RatSym.lean — T46 shared library (G1725–G1729): ℓ-th power residue symbols of rational integers at
  rational primes q ≢ 1 (mod ℓ) are trivial (q = K1 + 1 prime, ℓ = n + 2 prime, q^f = 1 + ℓE).

    geoN          1 + K1·(1 + q + … + q^(f−1)) = q^f
    geo_ell       ℓ ∤ q − 1 ⇒ ℓ ∣ 1 + q + … + q^(f−1)
    exp_split     E = (q − 1)·T
    fq_pow_q1     x ≠ 0 in 𝔽_q ⇒ x^(q−1) = 1
    rat_sym       x ≠ 0 in 𝔽_q ⇒ x^E = 1
    rat_sym_int   q ∤ a ⇒ a^E ≡ 1 (mod q)
    rat_sym_phi   q ∤ a ⇒ a^E = 1 + q·W in ℤ[ζ_ℓ]
    zeta_pow_mod  ζ^(cℓ + r) = ζ^r   (with LibJacobiFull.tpow_ne_one′: ζ^E ≠ 1 when ℓ ∤ E)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobPhi
import lib.PrimeBridge
import lib.TPowPi
import lib.SigmaPhi

namespace LibRatSym
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibZp LibHeckeHom

/-- 1 + q + … + q^(f−1) -/
def geo (q : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => geo q f + q ^ f

theorem geoN (K1 : Nat) : ∀ f, 1 + K1 * geo (K1 + 1) f = (K1 + 1) ^ f
  | 0 => rfl
  | f + 1 => by
    show 1 + K1 * (geo (K1 + 1) f + (K1 + 1) ^ f) = (K1 + 1) ^ f * (K1 + 1)
    rw [Nat.mul_add, ← Nat.add_assoc, geoN K1 f, Nat.mul_comm K1, Nat.mul_succ, Nat.add_comm]

theorem castN_mulN {R : Type} (K : CRing R) (a b : Nat) : castN K (a * b) = K.mul (castN K a) (castN K b) :=
  LibFrob.castN_mul K a b

/-- **ℓ ∤ q − 1, q^f ≡ 1 (mod ℓ) ⇒ ℓ ∣ 1 + q + … + q^(f−1).** -/
theorem geo_ell (n : Nat) (hl : LibPrimePow.Prime (n + 2)) (K1 f E : Nat) (hE : (K1 + 1) ^ f = 1 + (n + 2) * E)
    (hq1 : ∀ c, K1 ≠ c * (n + 2)) : ∃ T, geo (K1 + 1) f = T * (n + 2) := by
  have hp : Prime1 (n + 1) := LibPrimeB.prime1_of_prime hl
  let F := znR (n + 1)
  have h10 := LibFrobPhi.one_ne_zero (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hc := LibFrobPhi.castN_q_zero (n + 1)
  have e1 : castN F (1 + K1 * geo (K1 + 1) f) = castN F (1 + (n + 2) * E) := by rw [geoN, hE]
  rw [LibBinom.castN_add, LibBinom.castN_add, castN_mulN, castN_mulN, show castN F (n + 2) = castN F (n + 1 + 1) from rfl, hc] at e1
  have e2 : F.mul (castN F K1) (castN F (geo (K1 + 1) f)) = F.zero := by
    have : F.mul (castN F K1) (castN F (geo (K1 + 1) f))
        = F.add (F.add (castN F 1) (F.mul (castN F K1) (castN F (geo (K1 + 1) f)))) (F.neg (castN F 1)) := by
      generalize castN F 1 = u; generalize F.mul (castN F K1) (castN F (geo (K1 + 1) f)) = v; lib_ring
    rw [this, e1]; generalize castN F 1 = u; generalize castN F E = v; lib_ring
  cases zp_noZD (n + 1) hp _ _ e2 with
  | inl h => obtain ⟨c, hc'⟩ := LibIntDvdCast.castN_zero_dvd F (n + 1) hp hc h10 K1 h; exact absurd hc' (hq1 c)
  | inr h => exact LibIntDvdCast.castN_zero_dvd F (n + 1) hp hc h10 _ h

/-- **E = (q − 1)·T.** -/
theorem exp_split (n : Nat) (hl : LibPrimePow.Prime (n + 2)) (K1 f E : Nat) (hE : (K1 + 1) ^ f = 1 + (n + 2) * E)
    (hq1 : ∀ c, K1 ≠ c * (n + 2)) : ∃ T, E = K1 * T := by
  obtain ⟨T, hT⟩ := geo_ell n hl K1 f E hE hq1
  refine ⟨T, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (n + 1)) ?_⟩
  have e := (geoN K1 f).trans hE
  rw [hT] at e
  have e2 : (n + 2) * E = K1 * (T * (n + 2)) :=
    (Nat.succ.inj ((Nat.add_comm (K1 * (T * (n + 2))) 1).trans (e.trans (Nat.add_comm 1 ((n + 2) * E))))).symm
  rw [e2]; lib_nat

/-- **x ≠ 0 in 𝔽_q ⇒ x^(q−1) = 1.** -/
theorem fq_pow_q1 (K1 : Nat) (hp : Prime1 K1) (x : ZN K1) (hx : x ≠ (znR K1).zero) : pw (znR K1) x K1 = (znR K1).one := by
  let F := znR K1
  have e := LibFermat.fermat K1 hp x
  have e2 : F.mul x (F.add (pw F x K1) (F.neg F.one)) = F.zero := by
    have : F.mul x (F.add (pw F x K1) (F.neg F.one)) = F.add (F.mul (pw F x K1) x) (F.neg x) := by
      generalize pw F x K1 = u; lib_ring
    rw [this]; show F.add (pw F x (K1 + 1)) (F.neg x) = F.zero; rw [e]; lib_ring
  cases zp_noZD K1 hp _ _ e2 with
  | inl h => exact absurd h hx
  | inr h =>
    have : pw F x K1 = F.add (F.add (pw F x K1) (F.neg F.one)) F.one := by generalize pw F x K1 = u; lib_ring
    rw [this, h]; lib_ring

/-- **x^E = 1 for x ≠ 0 in 𝔽_q.** -/
theorem rat_sym (n : Nat) (hl : LibPrimePow.Prime (n + 2)) (K1 : Nat) (hp : Prime1 K1) (f E : Nat)
    (hE : (K1 + 1) ^ f = 1 + (n + 2) * E) (hq1 : ∀ c, K1 ≠ c * (n + 2)) (x : ZN K1) (hx : x ≠ (znR K1).zero) :
    pw (znR K1) x E = (znR K1).one := by
  obtain ⟨T, hT⟩ := exp_split n hl K1 f E hE hq1
  rw [hT, LibEuler.pw_mul_r, fq_pow_q1 K1 hp x hx, LibFermat.pw_one]

/-- **q ∤ a ⇒ a^E ≡ 1 (mod q).** -/
theorem rat_sym_int (n : Nat) (hl : LibPrimePow.Prime (n + 2)) (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (f E : Nat)
    (hE : (K1 + 1) ^ f = 1 + (n + 2) * E) (hq1 : ∀ c, K1 ≠ c * (n + 2)) (a : Int)
    (ha : ∀ c : Int, a ≠ LibInt.intR.mul c (Int.ofNat (K1 + 1))) :
    ∃ c : Int, pw LibInt.intR a E = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul c (Int.ofNat (K1 + 1))) := by
  let F := znR K1
  have hz := castZ_hom F
  have h10 := LibFrobPhi.one_ne_zero K1 h1
  have hx : castZ F a ≠ F.zero := fun h => by
    obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd F K1 hp (LibFrobPhi.castN_q_zero K1) h10 a h
    exact ha c hc
  obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd F K1 hp (LibFrobPhi.castN_q_zero K1) h10
    (LibInt.intR.add (pw LibInt.intR a E) (LibInt.intR.neg LibInt.intR.one)) (by
      rw [hz.2.2.1, LibFrobCyc.hom_neg LibInt.intR F _ hz, LibFrobCyc.hom_pw LibInt.intR F _ hz, hz.2.1,
        rat_sym n hl K1 hp f E hE hq1 _ hx]; lib_ring)
  refine ⟨c, ?_⟩
  rw [← hc]; generalize pw LibInt.intR a E = u; lib_ring

/-- **q ∤ a ⇒ a^E = 1 + q·W in ℤ[ζ_ℓ].** -/
theorem rat_sym_phi (n : Nat) (hl : LibPrimePow.Prime (n + 2)) (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (f E : Nat)
    (hE : (K1 + 1) ^ f = 1 + (n + 2) * E) (hq1 : ∀ c, K1 ≠ c * (n + 2)) (a : Int)
    (ha : ∀ c : Int, a ≠ LibInt.intR.mul c (Int.ofNat (K1 + 1))) :
    ∃ W : TP Int n, pw (phiR n) (mono LibInt.intR n 0 a) E
      = (phiR n).add (phiR n).one ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) W) := by
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  obtain ⟨c, hc⟩ := rat_sym_int n hl K1 h1 hp f E hE hq1 a ha
  refine ⟨mono LibInt.intR n 0 c, ?_⟩
  rw [← LibFrobCyc.hom_pw LibInt.intR (phiR n) _ hm, hc,
    show mono LibInt.intR n 0 (LibInt.intR.add LibInt.intR.one (LibInt.intR.mul c (Int.ofNat (K1 + 1))))
      = (phiR n).add (mono LibInt.intR n 0 LibInt.intR.one) ((phiR n).mul (mono LibInt.intR n 0 c) (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))))
      from (hm.2.2.1 _ _).trans (congrArg _ (hm.2.2.2 _ _)),
    show mono LibInt.intR n 0 LibInt.intR.one = (phiR n).one from hm.2.1]
  generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) = Q; lib_ring

/-- **ζ^(cℓ + r) = ζ^r.** -/
theorem zeta_pow_mod (n : Nat) (hn : 1 ≤ n) (c r : Nat) :
    pw (phiR n) (tt LibInt.intR n) (c * (n + 2) + r) = pw (phiR n) (tt LibInt.intR n) r := by
  rw [LibEuler.pw_add_r (phiR n), Nat.mul_comm, LibEuler.pw_mul_r, LibPhiProj.t_pow_phi n hn, LibFermat.pw_one]
  generalize pw (phiR n) (tt LibInt.intR n) r = u; lib_ring

end LibRatSym

#print axioms LibRatSym.geoN
#print axioms LibRatSym.castN_mulN
#print axioms LibRatSym.geo_ell
#print axioms LibRatSym.exp_split
#print axioms LibRatSym.fq_pow_q1
#print axioms LibRatSym.rat_sym
#print axioms LibRatSym.rat_sym_int
#print axioms LibRatSym.rat_sym_phi
#print axioms LibRatSym.zeta_pow_mod
