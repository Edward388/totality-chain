/-
  lang/SplitHasseD — T43, cycle 117: every sextic twist y² = x³ + D at split p = 6t + 7: ψ_{p²}(D) ≡ −ψ_p(D)² (mod p).

  Over 𝔽_{p²}: ψ ≡ −C((p²−1)/2, (p²−1)/3) D^((p²−1)/6) (FinHasseD), Lucas gives C ≡ C(3t + 3, 2t + 2)², and with u = D^((p−1)/6),
  D^((p²−1)/6) = u^(p+1) = u² (Fermat). Over 𝔽_p (the FF instance ffp): ψ ≡ −C(3t + 3, 2t + 2) u. Hence
    split_hasseD     castZ ψ_{p²}(D) = −(castZ ψ_p(D))²   in 𝔽_p.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.FinHasseD
import lang.SplitHasse3

namespace SplitHasseD

open FTAChain ZMod YMChain FiniteRecChain LibRing Frobenius

theorem hK (t : Nat) : (2 * (3 * t + 2) + 1 + 1 + 1 + 1) * (3 * t + 2 + 1) = 3 * (6 * t * t + 14 * t + 7) + 3 := by lib_nat
theorem iK (t : Nat) : 6 * t * t + 14 * t + 7 + 1 = (t + 1) * ((2 * (3 * t + 2) + 1 + 1 + 1) + 1) := by lib_nat

theorem cast_cube {R : Type} [DecidableEq R] (F : FinField.FF R) (a : R) :
    sumK LibInt.intR (fun x => FinField.chi F (F.K.add (FinCubic.cube F x) a)) F.els
      = sumK LibInt.intR (fun x => FinField.chi F (F.K.add (Frobenius.pw F.K x 3) a)) F.els := by
  apply sumK_ext; intro x
  rw [show FinCubic.cube F x = Frobenius.pw F.K x 3 by show F.K.mul x (F.K.mul x x) = F.K.mul (F.K.mul (F.K.mul F.K.one x) x) x; lib_ring]

theorem split_hasseD (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) (D : Zp (2 * (3 * t + 2) + 1 + 1)) :
    castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero))
      = (ring (2 * (3 * t + 2) + 1 + 1)).neg ((ring (2 * (3 * t + 2) + 1 + 1)).mul (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D)) (castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D))) := by
  -- 𝔽_p side
  have h1 : castZ (ring (2 * (3 * t + 2) + 1 + 1)) (FinCubic.psi (FinField.ffp (3 * t + 2) hpr) D) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1))) := by
    show castZ (FinField.ffp (3 * t + 2) hpr).K (sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (3 * t + 2) hpr) ((FinField.ffp (3 * t + 2) hpr).K.add (FinCubic.cube (FinField.ffp (3 * t + 2) hpr) x) D)) (FinField.ffp (3 * t + 2) hpr).els) = _
    rw [cast_cube, FinCast.cast_sum_ff]
    exact FinHasseD.fin_hasseD (FinField.ffp (3 * t + 2) hpr) D t rfl
  -- 𝔽_{p²} side
  have hk : (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = 3 * (6 * t * t + 14 * t + 7) + 3 := SplitHasse3.hF3 t
  have h2 : castZ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (FinCubic.psi (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero))
      = (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.neg ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.mul (nsm (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (Fq2Inst.ffq (3 * t + 2) hpr n hn).K.one)
          (Frobenius.pw (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (6 * t * t + 14 * t + 7 + 1))) := by
    show castZ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (3 * t + 2) hpr n hn) ((Fq2Inst.ffq (3 * t + 2) hpr n hn).K.add (FinCubic.cube (Fq2Inst.ffq (3 * t + 2) hpr n hn) x) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero))) (Fq2Inst.ffq (3 * t + 2) hpr n hn).els) = _
    rw [cast_cube, FinCast.cast_sum_ff, hk, FinHasseD.fin_hasseD (Fq2Inst.ffq (3 * t + 2) hpr n hn) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) (6 * t * t + 14 * t + 7) hk,
      nsm_eq_mul, SplitHasse3.ia3 t, SplitHasse3.ic3 t,
      Lucas.lucas (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (2 * (3 * t + 2) + 1) hpr (QuadFrob.char_quad (2 * (3 * t + 2) + 1) n) (3 * t + 3) (2 * t + 2)
        (SplitHasse3.lt3 t) (SplitHasse3.lt3' t)]
  have hu : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (6 * t * t + 14 * t + 7 + 1)
      = (ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1)) := by
    rw [iK t, ← TwoPower.pwpow]
    show (ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1)) (2 * (3 * t + 2) + 1 + 1 + 1)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1)) = _
    rw [ZMod.fermat (2 * (3 * t + 2) + 1) hpr]
  have h2p := congrArg Prod.fst h2
  rw [show castZ (Fq2Inst.ffq (3 * t + 2) hpr n hn).K = castZ (Quad.quad (ring (2 * (3 * t + 2) + 1 + 1)) n) from rfl, FinCast.castZ_quad] at h2p
  refine h2p.trans ?_
  show (ring (2 * (3 * t + 2) + 1 + 1)).neg ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul (nsm (Fq2.G2 (2 * (3 * t + 2) + 1) n) _ (Fq2.G2 (2 * (3 * t + 2) + 1) n).one) (Frobenius.pw (Fq2.G2 (2 * (3 * t + 2) + 1) n) (D, (ring (2 * (3 * t + 2) + 1 + 1)).zero) _)).1 = _
  rw [QuadFrob.pw_embed (2 * (3 * t + 2) + 1) n, show nsm (Fq2.G2 (2 * (3 * t + 2) + 1) n) (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (Fq2.G2 (2 * (3 * t + 2) + 1) n).one
      = (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one, nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).zero)
      from QuadFrob.nsm_quad (2 * (3 * t + 2) + 1) n _ _ _]
  rw [show nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2) * C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).zero = (ring (2 * (3 * t + 2) + 1 + 1)).zero from QuadFrob.nsm_zero' (2 * (3 * t + 2) + 1) _,
    Fq2.embed_mul, hu, h1]
  show (ring (2 * (3 * t + 2) + 1 + 1)).neg ((ring (2 * (3 * t + 2) + 1 + 1)).mul (nsm (ring (2 * (3 * t + 2) + 1 + 1)) ((C (3 * t + 3) (2 * t + 2)) * (C (3 * t + 3) (2 * t + 2))) (ring (2 * (3 * t + 2) + 1 + 1)).one) ((ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1)))) = _
  rw [nsm_mul_nat, nsm_eq_mul (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2)) (nsm (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2)) (ring (2 * (3 * t + 2) + 1 + 1)).one), nsm_eq_mul (ring (2 * (3 * t + 2) + 1 + 1)) (C (3 * t + 3) (2 * t + 2)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) D (t + 1))]
  lib_ring

end SplitHasseD

#print axioms SplitHasseD.hK
#print axioms SplitHasseD.iK
#print axioms SplitHasseD.cast_cube
#print axioms SplitHasseD.split_hasseD
