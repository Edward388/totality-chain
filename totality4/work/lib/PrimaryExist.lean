/-
  lib/PrimaryExist.lean — T46 shared library (G1683): primary normalisation in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1, π = 1 − ζ):
  if ℓ ∤ c = Σ a_i (i.e. π ∤ α) then for some k < ℓ, ζ^k·α ≡ c (mod π²).

    castN_val_eq  castN z.val = z in 𝔽_p
    find_k        ℓ ∤ c ⇒ ∃ k < ℓ, d − k·c ∈ ℓℤ
    primary_exist ∃ k < ℓ, ∃ R, ζ^k·α = c + π²·R
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPowPi
import lib.PiAdic
import lib.SplitNorm

namespace LibPrimaryExist
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibEulerCrit LibZp LibHeckeHom

theorem castN_val_eq (k1 : Nat) (z : ZN k1) : castN (znR k1) z.val = z :=
  ext k1 ((LibFermat.castN_val k1 z.val).trans (md_of_lt (pos k1) z.property))

theorem find_k (m : Nat) (hp : Prime1 (k m)) (c d : Int)
    (hc : ∀ q : Int, c ≠ LibInt.intR.mul q (Int.ofNat (k m + 1))) :
    ∃ kk : Nat, kk < k m + 1 ∧ ∃ q : Int,
      LibInt.intR.add d (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat kk) c)) = LibInt.intR.mul q (Int.ofNat (k m + 1)) := by
  let F := znR (k m)
  have hz := castZ_hom F
  have h10 : F.one ≠ F.zero := LibFpData.one_ne m
  have hx : castZ F c ≠ F.zero := fun h => by
    obtain ⟨q, hq⟩ := LibIntDvdCast.castZ_zero_dvd F (k m) hp (LibFFInst.castN_p_zero m) h10 c h
    exact hc q hq
  obtain ⟨y, hy⟩ := zp_inv (k m) hp _ hx
  let z := F.mul y (castZ F d)
  refine ⟨z.val, z.property, ?_⟩
  refine LibIntDvdCast.castZ_zero_dvd F (k m) hp (LibFFInst.castN_p_zero m) h10 _ ?_
  rw [hz.2.2.1, LibFrobCyc.hom_neg LibInt.intR F _ hz, hz.2.2.2]
  show F.add (castZ F d) (F.neg (F.mul (castN F z.val) (castZ F c))) = F.zero
  rw [castN_val_eq]
  show F.add (castZ F d) (F.neg (F.mul (F.mul y (castZ F d)) (castZ F c))) = F.zero
  have e : F.mul (F.mul y (castZ F d)) (castZ F c) = F.mul (castZ F d) (F.mul (castZ F c) y) := by
    generalize castZ F d = a; generalize castZ F c = b; lib_ring
  rw [e, hy]; generalize castZ F d = a; lib_ring

variable (n : Nat)

/-- **Primary normalisation: ζ^k α ≡ c (mod π²).** -/
theorem primary_exist (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (α : TP Int n)
    (hc : ∀ q : Int, sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1)) ≠ LibInt.intR.mul q (Int.ofNat (n + 2))) :
    ∃ kk : Nat, kk < n + 2 ∧ ∃ R : TP Int n,
      (phiR n).mul (pw (phiR n) (tt LibInt.intR n) kk) α
        = (phiR n).add (mono LibInt.intR n 0 (sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1))))
            ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R) := by
  obtain ⟨j, hj⟩ := LibFrobEll.prime_odd n hn hl
  have e0 : n + 1 = 2 * j := Nat.succ.inj hj
  cases j with
  | zero => exact Nat.noConfusion e0
  | succ m =>
    have e' : n + 1 = k m := e0
    have hp : Prime1 (k m) := e' ▸ LibPrimeB.prime1_of_prime hl
    have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
    obtain ⟨β, hβ⟩ := LibPiAdic.pi_digit n hn hl α
    obtain ⟨γ, hγ⟩ := LibPiAdic.pi_digit n hn hl β
    generalize sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1)) = c at hc hβ ⊢
    generalize sum (toSemi LibInt.intR) (coeff LibInt.intR n β) (rng (n + 1)) = d at hγ
    obtain ⟨kk, hkk, q, hq⟩ := find_k m hp c d (fun q h => by rw [← e'] at h; exact hc q h)
    rw [← e'] at hkk hq
    refine ⟨kk, hkk, ?_⟩
    obtain ⟨W, hW⟩ := LibTPowPi.tpow_pi n kk
    obtain ⟨u, _, _, hu⟩ := LibEllFactor.ell_factor n hn hl
    generalize hP : LibNormOneMinus.oneSubT n = P at hβ hγ hW hu ⊢
    have m1 : (phiR n).mul (mono LibInt.intR n 0 (Int.ofNat kk)) (mono LibInt.intR n 0 c)
        = mono LibInt.intR n 0 (LibInt.intR.mul (Int.ofNat kk) c) := (hm.2.2.2 _ _).symm
    have m2 : (phiR n).neg (mono LibInt.intR n 0 (LibInt.intR.mul (Int.ofNat kk) c))
        = mono LibInt.intR n 0 (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat kk) c)) :=
      (LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm _).symm
    have m3 : (phiR n).add (mono LibInt.intR n 0 d) (mono LibInt.intR n 0 (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat kk) c)))
        = mono LibInt.intR n 0 (LibInt.intR.add d (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat kk) c))) := (hm.2.2.1 _ _).symm
    have m4 : mono LibInt.intR n 0 (LibInt.intR.mul q (Int.ofNat (n + 2)))
        = (phiR n).mul (mono LibInt.intR n 0 q) (mono LibInt.intR n 0 (Int.ofNat (n + 2))) := hm.2.2.2 _ _
    have hDK : (phiR n).add (mono LibInt.intR n 0 d) ((phiR n).neg ((phiR n).mul (castN (phiR n) kk) (mono LibInt.intR n 0 c)))
        = (phiR n).mul (mono LibInt.intR n 0 q) ((phiR n).mul (pw (phiR n) P (n + 1)) u) := by
      rw [LibValOneMinus.castN_phi, m1, m2, m3, hq, m4, hu]
    have step : (phiR n).mul (pw (phiR n) (tt LibInt.intR n) kk) α
        = (phiR n).add ((phiR n).add (mono LibInt.intR n 0 c)
            ((phiR n).mul P ((phiR n).add (mono LibInt.intR n 0 d) ((phiR n).neg ((phiR n).mul (castN (phiR n) kk) (mono LibInt.intR n 0 c))))))
          ((phiR n).mul ((phiR n).mul P P)
            ((phiR n).add ((phiR n).add ((phiR n).add γ ((phiR n).neg ((phiR n).mul (castN (phiR n) kk) (mono LibInt.intR n 0 d))))
              ((phiR n).neg ((phiR n).mul ((phiR n).mul (castN (phiR n) kk) P) γ)))
              ((phiR n).add ((phiR n).add ((phiR n).mul W (mono LibInt.intR n 0 c)) ((phiR n).mul ((phiR n).mul P W) (mono LibInt.intR n 0 d)))
                ((phiR n).mul ((phiR n).mul P ((phiR n).mul P W)) γ)))) := by
      rw [hβ, hγ, hW]
      generalize castN (phiR n) kk = K; generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D
      lib_ring
    rw [step, hDK]
    refine ⟨(phiR n).add
      ((phiR n).add ((phiR n).add ((phiR n).add γ ((phiR n).neg ((phiR n).mul (castN (phiR n) kk) (mono LibInt.intR n 0 d))))
        ((phiR n).neg ((phiR n).mul ((phiR n).mul (castN (phiR n) kk) P) γ)))
        ((phiR n).add ((phiR n).add ((phiR n).mul W (mono LibInt.intR n 0 c)) ((phiR n).mul ((phiR n).mul P W) (mono LibInt.intR n 0 d)))
          ((phiR n).mul ((phiR n).mul P ((phiR n).mul P W)) γ)))
      ((phiR n).mul (mono LibInt.intR n 0 q) ((phiR n).mul (pw (phiR n) P n) u)), ?_⟩
    rw [show pw (phiR n) P (n + 1) = (phiR n).mul (pw (phiR n) P n) P from rfl]
    generalize castN (phiR n) kk = K; generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D
    generalize mono LibInt.intR n 0 q = Q; generalize pw (phiR n) P n = X
    lib_ring

end LibPrimaryExist

#print axioms LibPrimaryExist.castN_val_eq
#print axioms LibPrimaryExist.find_k
#print axioms LibPrimaryExist.primary_exist
