/-
  lib/PrimaryUnique.lean — T46 shared library (G1685): the exponent of the primary normalisation is unique
  (ℓ = n + 2 prime, n ≥ 1, π = 1 − ζ).

    digit1          c + π·x ≡ 0 (mod π²) with c, x ∈ ℤ ⇒ ℓ ∣ c and ℓ ∣ x
    primary_digit   ζ^k α ≡ c′ (mod π²), α = c + π(d + πγ) ⇒ ℓ ∣ d − k c
    castN_inj_lt    k, k′ < p and k ≡ k′ in 𝔽_p ⇒ k = k′
    primary_unique  ℓ ∤ c, ζ^k α ≡ c₁, ζ^{k′} α ≡ c₂ (mod π²), k, k′ < ℓ ⇒ k = k′
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimaryExist

namespace LibPrimaryUnique
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibEulerCrit LibZp LibHeckeHom

variable (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

include hn hl in
/-- **c + πx ∈ π² ⇒ ℓ ∣ c, ℓ ∣ x.** -/
theorem digit1 (c x : Int) (R : TP Int n)
    (h : (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul (LibNormOneMinus.oneSubT n) (mono LibInt.intR n 0 x))
      = (phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R) :
    (∃ q : Int, c = LibInt.intR.mul q (Int.ofNat (n + 2))) ∧ (∃ q : Int, x = LibInt.intR.mul q (Int.ofNat (n + 2))) := by
  generalize hP : LibNormOneMinus.oneSubT n = P at h
  have hc : ∃ q : Int, c = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
    refine LibPiAdic.pi_int n hn hl c ⟨(phiR n).add ((phiR n).mul P R) ((phiR n).neg (mono LibInt.intR n 0 x)), ?_⟩
    rw [hP]
    have e : mono LibInt.intR n 0 c = (phiR n).add ((phiR n).mul ((phiR n).mul P P) R) ((phiR n).neg ((phiR n).mul P (mono LibInt.intR n 0 x))) := by
      rw [← h]; generalize mono LibInt.intR n 0 c = C; lib_ring
    rw [e]; generalize mono LibInt.intR n 0 x = X; lib_ring
  refine ⟨hc, ?_⟩
  obtain ⟨q, hq⟩ := hc
  obtain ⟨E, hE⟩ := LibPiAdic.int_pi n hn hl q
  rw [← hq, hP] at hE
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := match n, hn with
    | 0, h => absurd h (Nat.not_succ_le_zero 0)
    | n' + 1, _ => ⟨n', rfl⟩
  refine LibPiAdic.pi_int (n' + 1) hn hl x ⟨(phiR (n' + 1)).add R ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') E)), ?_⟩
  rw [hP]
  have e2 : (phiR (n' + 1)).mul P (mono LibInt.intR (n' + 1) 0 x)
      = (phiR (n' + 1)).add ((phiR (n' + 1)).mul ((phiR (n' + 1)).mul P P) R) ((phiR (n' + 1)).neg (mono LibInt.intR (n' + 1) 0 c)) := by
    rw [← h]; generalize mono LibInt.intR (n' + 1) 0 c = C; lib_ring
  have hE' : mono LibInt.intR (n' + 1) 0 c = (phiR (n' + 1)).mul ((phiR (n' + 1)).mul ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') P) P) E := hE
  have z := LibPhiDomain.pi_cancel (n' + 1) hn ((phiR (n' + 1)).add (mono LibInt.intR (n' + 1) 0 x)
      ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul P ((phiR (n' + 1)).add R ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') E)))))) (by
    show (phiR (n' + 1)).mul (LibNormOneMinus.oneSubT (n' + 1)) _ = _
    rw [hP]
    have e3 : (phiR (n' + 1)).mul P ((phiR (n' + 1)).add (mono LibInt.intR (n' + 1) 0 x)
        ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul P ((phiR (n' + 1)).add R ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') E))))))
        = (phiR (n' + 1)).add ((phiR (n' + 1)).mul P (mono LibInt.intR (n' + 1) 0 x))
            ((phiR (n' + 1)).add ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul ((phiR (n' + 1)).mul P P) R))
              ((phiR (n' + 1)).mul ((phiR (n' + 1)).mul ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') P) P) E)) := by
      generalize mono LibInt.intR (n' + 1) 0 x = X; generalize pw (phiR (n' + 1)) P n' = Y; lib_ring
    rw [e3, e2, ← hE']
    generalize mono LibInt.intR (n' + 1) 0 c = C; lib_ring)
  have e4 : mono LibInt.intR (n' + 1) 0 x = (phiR (n' + 1)).add ((phiR (n' + 1)).add (mono LibInt.intR (n' + 1) 0 x)
      ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul P ((phiR (n' + 1)).add R ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') E))))))
      ((phiR (n' + 1)).mul P ((phiR (n' + 1)).add R ((phiR (n' + 1)).neg ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') E)))) := by
    generalize mono LibInt.intR (n' + 1) 0 x = X; generalize pw (phiR (n' + 1)) P n' = Y; lib_ring
  rw [e4, z]; generalize (phiR (n' + 1)).mul P _ = Z; lib_ring

include hn hl in
/-- **ζ^k α ≡ c′ (mod π²) ⇒ ℓ ∣ d − k c** (c, d the first two π-digits of α). -/
theorem primary_digit (c d c' : Int) (γ R : TP Int n) (kk : Nat)
    (h : (phiR n).mul (pw (phiR n) (tt LibInt.intR n) kk)
        ((phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul (LibNormOneMinus.oneSubT n)
          ((phiR n).add (mono LibInt.intR n 0 d) ((phiR n).mul (LibNormOneMinus.oneSubT n) γ))))
      = (phiR n).add (mono LibInt.intR n 0 c') ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)) :
    ∃ q : Int, LibInt.intR.add d (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat kk) c)) = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  obtain ⟨W, hW⟩ := LibTPowPi.tpow_pi n kk
  rw [hW, LibValOneMinus.castN_phi] at h
  have mA : ∀ a b : Int, mono LibInt.intR n 0 (LibInt.intR.add a b) = (phiR n).add (mono LibInt.intR n 0 a) (mono LibInt.intR n 0 b) :=
    fun a b => hm.2.2.1 a b
  have mN : ∀ a : Int, mono LibInt.intR n 0 (LibInt.intR.neg a) = (phiR n).neg (mono LibInt.intR n 0 a) :=
    fun a => LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm a
  have mM : ∀ a b : Int, mono LibInt.intR n 0 (LibInt.intR.mul a b) = (phiR n).mul (mono LibInt.intR n 0 a) (mono LibInt.intR n 0 b) :=
    fun a b => hm.2.2.2 a b
  generalize hP : LibNormOneMinus.oneSubT n = P at h
  refine (digit1 n hn hl (LibInt.intR.add c (LibInt.intR.neg c')) _
    ((phiR n).add R ((phiR n).neg ((phiR n).add ((phiR n).add ((phiR n).add γ
      ((phiR n).neg ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat kk)) (mono LibInt.intR n 0 d))))
      ((phiR n).neg ((phiR n).mul ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat kk)) P) γ)))
      ((phiR n).add ((phiR n).add ((phiR n).mul W (mono LibInt.intR n 0 c)) ((phiR n).mul ((phiR n).mul P W) (mono LibInt.intR n 0 d)))
        ((phiR n).mul ((phiR n).mul P ((phiR n).mul P W)) γ))))) ?_).2
  rw [hP, mA, mN, mA, mN, mM]
  have e : (phiR n).mul ((phiR n).mul P P) R = (phiR n).add
      ((phiR n).mul ((phiR n).add ((phiR n).add (phiR n).one ((phiR n).neg ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat kk)) P)))
        ((phiR n).mul ((phiR n).mul P P) W))
        ((phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul P ((phiR n).add (mono LibInt.intR n 0 d) ((phiR n).mul P γ)))))
      ((phiR n).neg (mono LibInt.intR n 0 c')) := by
    rw [h]; generalize (phiR n).mul ((phiR n).mul P P) R = Z; lib_ring
  have e5 : ∀ Z : TP Int n, (phiR n).mul ((phiR n).mul P P) ((phiR n).add R ((phiR n).neg Z))
      = (phiR n).add ((phiR n).mul ((phiR n).mul P P) R) ((phiR n).neg ((phiR n).mul ((phiR n).mul P P) Z)) := fun Z => by lib_ring
  rw [e5, e]
  generalize mono LibInt.intR n 0 (Int.ofNat kk) = K; generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D
  generalize mono LibInt.intR n 0 c' = C'
  lib_ring

theorem castZ_mul_ell (m : Nat) (q : Int) :
    castZ (znR (k m)) (LibInt.intR.mul q (Int.ofNat (k m + 1))) = (znR (k m)).zero := by
  rw [(castZ_hom (znR (k m))).2.2.2, show castZ (znR (k m)) (Int.ofNat (k m + 1)) = castN (znR (k m)) (k m + 1) from rfl,
    LibFFInst.castN_p_zero m]; generalize castZ (znR (k m)) q = a; lib_ring

theorem castN_inj_lt (k1 a b : Nat) (ha : a < k1 + 1) (hb : b < k1 + 1) (h : castN (znR k1) a = castN (znR k1) b) : a = b := by
  have e := congrArg Subtype.val h
  rw [LibFermat.castN_val, LibFermat.castN_val, md_of_lt (pos k1) ha, md_of_lt (pos k1) hb] at e
  exact e

include hn hl in
/-- **Uniqueness of the primary normalisation.** -/
theorem primary_unique (α : TP Int n)
    (hc : ∀ q : Int, sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1)) ≠ LibInt.intR.mul q (Int.ofNat (n + 2)))
    (k1 k2 : Nat) (h1 : k1 < n + 2) (h2 : k2 < n + 2) (c1 c2 : Int) (R1 R2 : TP Int n)
    (e1 : (phiR n).mul (pw (phiR n) (tt LibInt.intR n) k1) α
      = (phiR n).add (mono LibInt.intR n 0 c1) ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R1))
    (e2 : (phiR n).mul (pw (phiR n) (tt LibInt.intR n) k2) α
      = (phiR n).add (mono LibInt.intR n 0 c2) ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R2)) :
    k1 = k2 := by
  obtain ⟨j, hj⟩ := LibFrobEll.prime_odd n hn hl
  have e0 : n + 1 = 2 * j := Nat.succ.inj hj
  cases j with
  | zero => exact Nat.noConfusion e0
  | succ m =>
    have e' : n + 1 = k m := e0
    have hp : Prime1 (k m) := e' ▸ LibPrimeB.prime1_of_prime hl
    obtain ⟨β, hβ⟩ := LibPiAdic.pi_digit n hn hl α
    obtain ⟨γ, hγ⟩ := LibPiAdic.pi_digit n hn hl β
    generalize sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1)) = c at hc hβ
    generalize sum (toSemi LibInt.intR) (coeff LibInt.intR n β) (rng (n + 1)) = d at hγ
    rw [hβ, hγ] at e1 e2
    obtain ⟨q1, hq1⟩ := primary_digit n hn hl c d c1 γ R1 k1 e1
    obtain ⟨q2, hq2⟩ := primary_digit n hn hl c d c2 γ R2 k2 e2
    rw [show n + 2 = k m + 1 from congrArg Nat.succ e'] at hq1 hq2 hc h1 h2
    let F := znR (k m)
    have hz := castZ_hom F
    have f1 := congrArg (castZ F) hq1
    have f2 := congrArg (castZ F) hq2
    rw [castZ_mul_ell, hz.2.2.1, LibFrobCyc.hom_neg LibInt.intR F _ hz, hz.2.2.2] at f1 f2
    have hx : castZ F c ≠ F.zero := fun h => by
      obtain ⟨q, hq⟩ := LibIntDvdCast.castZ_zero_dvd F (k m) hp (LibFFInst.castN_p_zero m) (LibFpData.one_ne m) c h
      exact hc q hq
    obtain ⟨y, hy⟩ := zp_inv (k m) hp _ hx
    have g : castN F k1 = castN F k2 := by
      have a1 : castN F k1 = F.mul (castZ F d) y := by
        have : castZ F d = F.mul (castN F k1) (castZ F c) := by
          have f1' : F.add (castZ F d) (F.neg (F.mul (castZ F (Int.ofNat k1)) (castZ F c))) = F.zero := f1
          rw [show castZ F (Int.ofNat k1) = castN F k1 from rfl] at f1'
          have : castZ F d = F.add (F.add (castZ F d) (F.neg (F.mul (castN F k1) (castZ F c)))) (F.mul (castN F k1) (castZ F c)) := by
            generalize castZ F d = D; generalize F.mul (castN F k1) (castZ F c) = E; lib_ring
          rw [this, f1']; generalize F.mul (castN F k1) (castZ F c) = E; lib_ring
        rw [this, show F.mul (F.mul (castN F k1) (castZ F c)) y = F.mul (castN F k1) (F.mul (castZ F c) y) by
          generalize castN F k1 = A; generalize castZ F c = B; lib_ring, hy]; lib_ring
      have a2 : castN F k2 = F.mul (castZ F d) y := by
        have : castZ F d = F.mul (castN F k2) (castZ F c) := by
          have f2' : F.add (castZ F d) (F.neg (F.mul (castZ F (Int.ofNat k2)) (castZ F c))) = F.zero := f2
          rw [show castZ F (Int.ofNat k2) = castN F k2 from rfl] at f2'
          have : castZ F d = F.add (F.add (castZ F d) (F.neg (F.mul (castN F k2) (castZ F c)))) (F.mul (castN F k2) (castZ F c)) := by
            generalize castZ F d = D; generalize F.mul (castN F k2) (castZ F c) = E; lib_ring
          rw [this, f2']; generalize F.mul (castN F k2) (castZ F c) = E; lib_ring
        rw [this, show F.mul (F.mul (castN F k2) (castZ F c)) y = F.mul (castN F k2) (F.mul (castZ F c) y) by
          generalize castN F k2 = A; generalize castZ F c = B; lib_ring, hy]; lib_ring
      rw [a1, a2]
    exact castN_inj_lt (k m) k1 k2 h1 h2 g

end LibPrimaryUnique

#print axioms LibPrimaryUnique.digit1
#print axioms LibPrimaryUnique.primary_digit
#print axioms LibPrimaryUnique.castZ_mul_ell
#print axioms LibPrimaryUnique.castN_inj_lt
#print axioms LibPrimaryUnique.primary_unique
