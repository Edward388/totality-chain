/-
  lang/ValA1 — T49/T54 (step 6): **evaluation ℤ[C_ℓ] → ℤ/p^N at z = ψ_N(g) (the prime P_1)**.
  ψ_N = TeichN.psiN (P^(N'+1) = 0 in ℤ/(M + 1)), p − 1 = ℓn, e + 1 = n, z = ψ_(N,e+1)(g):
    psiN_one, psiN_pw, psiN_exp     ψ(1) = 1, ψ(x^m) = ψ(x)^m, ψ_e(x)^a = ψ_(ea)(x)
    z_ellN                          z^ℓ = 1
    phz_chiN                        φ_z(χ(x)) = ψ_(N,e+1)(x)
    jac_imageN                      φ_z(J(χ^a, χ^b)) = J(ψ_(N,(e+1)a), ψ_(N,(e+1)b))
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.TeichN
import lang.CycEis
import lang.RootAll

namespace ValA1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

variable (j M k N' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k)
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N' + 1) = (ring M).zero)

theorem psiN_one (e : Nat) : TeichN.psiN (j + 1) M N' e (ring (j + 1 + 1)).one = (ring M).one := by
  unfold TeichN.psiN
  rw [TeichChar.lift_one, RootAll.pw_one, RootAll.pw_one]

include hk hN0 in
theorem psiN_pw (e : Nat) (x : Zp (j + 1 + 1)) :
    ∀ m, TeichN.psiN (j + 1) M N' e (pw (ring (j + 1 + 1)) x m) = pw (ring M) (TeichN.psiN (j + 1) M N' e x) m
  | 0 => psiN_one j M N' e
  | m + 1 => by
    show TeichN.psiN (j + 1) M N' e ((ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x m) x) =
      (ring M).mul (pw (ring M) (TeichN.psiN (j + 1) M N' e x) m) (TeichN.psiN (j + 1) M N' e x)
    rw [TeichN.psiN_mul (j + 1) M k hk N' hN0, psiN_pw e x m]

theorem zero_pow_p : ∀ N'' : Nat, pw (ring M) (ring M).zero ((j + 1 + 1 + 1) ^ N'') = (ring M).zero
  | 0 => by show (ring M).mul (ring M).one (ring M).zero = (ring M).zero; lib_ring
  | N'' + 1 => by
    rw [show (j + 1 + 1 + 1) ^ (N'' + 1) = (j + 1 + 1 + 1) ^ N'' * (j + 1 + 1 + 1) from rfl, ← TwoPower.pwpow, zero_pow_p N'']
    exact GroupRingFrob.pw_zero_succ' (ring M) (j + 1 + 1)

theorem psiN_exp (e a : Nat) (x : Zp (j + 1 + 1)) :
    pw (ring M) (TeichN.psiN (j + 1) M N' e x) a = TeichN.psiN (j + 1) M N' (e * a) x := by
  unfold TeichN.psiN
  exact RootAll.pw_pw (ring M) _ e a

variable (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hk hN0 hg in
/-- **z^ℓ = 1**. -/
theorem z_ellN (kk n e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * n) (he : e + 1 = n) :
    pw (ring M) (TeichN.psiN (j + 1) M N' (e + 1) g) (kk + 1 + 1) = (ring M).one := by
  rw [psiN_exp, show (e + 1) * (kk + 1 + 1) = 1 * (j + 1 + 1) by rw [he, hN]; lib_nat, ← psiN_exp,
    ← psiN_pw j M k N' hk hN0 1 g (j + 1 + 1), hg.1, psiN_one]

include hk hN0 hpr hg in
/-- **φ_z(χ(x)) = ψ_(N,e+1)(x)**. -/
theorem phz_chiN (kk e : Nat) (hz : pw (ring M) (TeichN.psiN (j + 1) M N' (e + 1) g) (kk + 1 + 1) = (ring M).one)
    (x : Zp (j + 1 + 1)) :
    CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M N' (e + 1) g) (CycPrim.chi (kk + 1) j g x) =
      TeichN.psiN (j + 1) M N' (e + 1) x := by
  rw [CycEis.phz_chi (ring M) j g hpr hg (kk + 1) _ hz x]
  unfold CycChar.psi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, hx]
    unfold TeichN.psiN
    show (ring M).zero = pw (ring M) (pw (ring M) (TeichChar.lift (j + 1) M (ring (j + 1 + 1)).zero) ((j + 1 + 1 + 1) ^ N')) (e + 1)
    rw [show TeichChar.lift (j + 1) M (ring (j + 1 + 1)).zero = (ring M).zero from rfl, zero_pow_p j M N',
      GroupRingFrob.pw_zero_succ']
  · rw [ite_neg' _ _ hx, ← psiN_pw j M k N' hk hN0 (e + 1) g, (DLogF.dlog_spec (j + 1) hpr g hg x hx).1]

include hk hN0 hpr hg in
/-- **φ_z(J(χ^a, χ^b)) = J(ψ_(N,(e+1)a), ψ_(N,(e+1)b))**. -/
theorem jac_imageN (kk e a b : Nat) (hz : pw (ring M) (TeichN.psiN (j + 1) M N' (e + 1) g) (kk + 1 + 1) = (ring M).one) :
    CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M N' (e + 1) g)
        (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) a)
          (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) b)) =
      J2 (ring M) j (TeichN.psiN (j + 1) M N' ((e + 1) * a)) (TeichN.psiN (j + 1) M N' ((e + 1) * b)) := by
  have hmul := CycEis.phz_mul (ring M) (kk + 1) _ hz
  have hone := CycEis.phz_one (ring M) (kk + 1) (TeichN.psiN (j + 1) M N' (e + 1) g)
  rw [JprHom.j2_map (gring LibInt.intR (kk + 1)) (ring M) _ j (CycEis.phz_add (ring M) (kk + 1) _)
    (CycEis.phz_zero (ring M) (kk + 1) _) hmul]
  exact EisBridge.j2_congr (ring M) j _ _ _ _
    (fun x => (JprHom.map_pw (gring LibInt.intR (kk + 1)) (ring M) _ hmul hone _ a).trans
      ((congrArg (fun w => pw (ring M) w a) (phz_chiN j M k N' hk hN0 g hpr hg kk e hz x)).trans (psiN_exp j M N' (e + 1) a x)))
    (fun x => (JprHom.map_pw (gring LibInt.intR (kk + 1)) (ring M) _ hmul hone _ b).trans
      ((congrArg (fun w => pw (ring M) w b) (phz_chiN j M k N' hk hN0 g hpr hg kk e hz x)).trans (psiN_exp j M N' (e + 1) b x)))

end ValA1

#print axioms ValA1.psiN_one
#print axioms ValA1.psiN_pw
#print axioms ValA1.zero_pow_p
#print axioms ValA1.psiN_exp
#print axioms ValA1.z_ellN
#print axioms ValA1.phz_chiN
#print axioms ValA1.jac_imageN
