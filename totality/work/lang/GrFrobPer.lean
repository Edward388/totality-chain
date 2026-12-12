/-
  lang/GrFrobPer — T49 (residue fields without extensions): **in 𝔽_p[C_n] every y satisfies y^(p^e) = y when
  p^e ≡ 1 (mod n)**: y = Σ_a y(a) σ^a, the Frobenius is additive, (s σ^a)^(p^e) = s^(p^e) σ^(p^e a) = s σ^a.
    zp_fermat_pow     s^(p^e) = s in 𝔽_p
    nsm_q             ((n M + 1)·a = a in ℤ/n
    gr_per            y^(p^e) = y
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.GroupRingFrob
import lang.TwistPhi

namespace GrFrobPer

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius

theorem zp_fermat_pow (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) :
    ∀ e (s : Zp (k' + 1)), pw (ring (k' + 1)) s ((k' + 1 + 1) ^ e) = s
  | 0, s => (ring (k' + 1)).one_mul s
  | e + 1, s => by
    show pw (ring (k' + 1)) s ((k' + 1 + 1) ^ e * (k' + 1 + 1)) = s
    rw [← TwoPower.pwpow, zp_fermat_pow k' hq e s, ZMod.fermat k' hq s]

theorem nsm_q (m M : Nat) (a : Zp m) : nsm (ring m) ((m + 1) * M + 1) a = a := by
  have h1 : nsm (ring m) ((m + 1) * M + 1) (ring m).one = (ring m).one := Subtype.ext (by
    rw [nsm_one_val, show (m + 1) * M + 1 = 1 + M * (m + 1) by lib_nat, md_add_mul]
    rfl)
  rw [nsm_eq_mul, h1, (ring m).one_mul]

/-- **y^(p^e) = y in 𝔽_p[C_n].** -/
theorem gr_per (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (m e M : Nat)
    (hqe : (k' + 1 + 1) ^ e = (m + 1) * M + 1) (y : V (Zp (k' + 1)) (m + 1)) :
    pw (gring (ring (k' + 1)) m) y ((k' + 1 + 1) ^ e) = y := by
  have hd := GroupRingFrob.decomp (ring (k' + 1)) m y
  have hp : nsm (ring (k' + 1)) (k' + 1 + 1) (ring (k' + 1)).one = (ring (k' + 1)).zero := ZMod.char_p (k' + 1)
  calc pw (gring (ring (k' + 1)) m) y ((k' + 1 + 1) ^ e)
      = pw (gring (ring (k' + 1)) m)
          (sumK (gring (ring (k' + 1)) m) (fun a => GroupRingFrob.mono (ring (k' + 1)) m a (gt (ring (k' + 1)) m y a)) (GroupRing.L m))
          ((k' + 1 + 1) ^ e) := by rw [← hd]
    _ = sumK (gring (ring (k' + 1)) m)
          (fun a => pw (gring (ring (k' + 1)) m) (GroupRingFrob.mono (ring (k' + 1)) m a (gt (ring (k' + 1)) m y a)) ((k' + 1 + 1) ^ e))
          (GroupRing.L m) :=
        TwistPhi.frob_pk_sum (gring (ring (k' + 1)) m) k' hq (GroupRingFrob.char_G (ring (k' + 1)) m _ hp) _ e (GroupRing.L m)
    _ = sumK (gring (ring (k' + 1)) m) (fun a => GroupRingFrob.mono (ring (k' + 1)) m a (gt (ring (k' + 1)) m y a)) (GroupRing.L m) :=
        sumK_ext (gring (ring (k' + 1)) m) _ _ (fun a => by
          rw [GroupRingFrob.mono_pow, zp_fermat_pow k' hq e, hqe, nsm_q]) _
    _ = y := hd.symm

end GrFrobPer

#print axioms GrFrobPer.zp_fermat_pow
#print axioms GrFrobPer.nsm_q
#print axioms GrFrobPer.gr_per
