/-
  lang/CycExact — T54 for the Jacobi sum of ℤ[ζ_ℓ] (every prime ℓ = k + 2, 2t < ℓ): **J(ψ, ψ) lies in P_t exactly once**.
  ψ = u^dlog in ℤ[ζ_ℓ] = ℤ[C_ℓ]/(N) (CycUnit), p − 1 = ℓn, e + 1 = tn, z = ψ_(e+1)(g) = ((lift g)^p)^(e+1) ∈ ℤ/p²
  (TeichChar2), ι₂ = evaluation at z (CycEval):
    small_ne_one   0 < r < p − 1 ⇒ g^r ≠ 1
    z_ell          z^ℓ = 1
    gs_z           Σ_(a<ℓ) z^a = 0     (z − 1 is a unit: red z = g^(e+1) ≠ 1)
    psi_q          ψ(x) = [χ(x)]
    ev_psi         ι₂(ψ(x)) = ψ_(e+1)(x)   (the Teichmüller character)
    cyc_exact      red(ι₂ J(ψ, ψ)) = 0 and ι₂ J(ψ, ψ) ≠ 0 in ℤ/p²
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycEval
import lang.TeichChar3
import lang.PrimA

namespace CycExact

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

variable (j M : Nat) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hM : M + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1)) (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hg in
theorem small_ne_one (r : Nat) (h0 : 0 < r) (hr : r < j + 1 + 1) : pw (ring (j + 1 + 1)) g r ≠ (ring (j + 1 + 1)).one :=
  fun h => PrimA.not_dvd_small (j + 1 + 1) r h0 hr (hg.2 r h)

include hM hg in
/-- **z^ℓ = 1**. -/
theorem z_ell (k n e t : Nat) (hN : j + 1 + 1 = (k + 1 + 1) * n) (he : e + 1 = t * n) :
    pw (ring M) (TeichChar.psi (j + 1) M (e + 1) g) (k + 1 + 1) = (ring M).one := by
  have hL1 : pw (ring M) (pw (ring M) (TeichChar.lift (j + 1) M g) (j + 1 + 1 + 1)) 1 =
      pw (ring M) (TeichChar.lift (j + 1) M g) (j + 1 + 1 + 1) := by
    show (ring M).mul (ring M).one _ = _; lib_ring
  have hP : pw (ring M) (pw (ring M) (TeichChar.lift (j + 1) M g) (j + 1 + 1 + 1)) (j + 1 + 1) = (ring M).one :=
    calc pw (ring M) (pw (ring M) (TeichChar.lift (j + 1) M g) (j + 1 + 1 + 1)) (j + 1 + 1)
        = pw (ring M) (TeichChar.psi (j + 1) M 1 g) (j + 1 + 1) := by
          show _ = pw (ring M) (pw (ring M) (pw (ring M) (TeichChar.lift (j + 1) M g) (j + 1 + 1 + 1)) 1) (j + 1 + 1)
          rw [hL1]
      _ = TeichChar.psi (j + 1) M 1 (pw (ring (j + 1 + 1)) g (j + 1 + 1)) := (TeichChar.psi_pw (j + 1) M hM 1 g (j + 1 + 1)).symm
      _ = (ring M).one := by rw [hg.1]; exact TeichChar.psi_one (j + 1) M 1
  show pw (ring M) (pw (ring M) (pw (ring M) (TeichChar.lift (j + 1) M g) (j + 1 + 1 + 1)) (e + 1)) (k + 1 + 1) = _
  rw [TwoPower.pwpow (ring M) _ (e + 1) (k + 1 + 1), show (e + 1) * (k + 1 + 1) = (j + 1 + 1) * t by rw [he, hN]; lib_nat,
    ← TwoPower.pwpow (ring M) _ (j + 1 + 1) t, hP]
  exact NthEis.pw_one (ring M) t

include hpr hM hg in
/-- **Σ_(a<ℓ) z^a = 0** in ℤ/p². -/
theorem gs_z (k n e t : Nat) (hN : j + 1 + 1 = (k + 1 + 1) * n) (he : e + 1 = t * n) (hlt : e + 1 < j + 1 + 1) :
    CycChar.gs (ring M) (TeichChar.psi (j + 1) M (e + 1) g) (k + 1 + 1) = (ring M).zero := by
  have hm := CycEis.gs_mul (ring M) (TeichChar.psi (j + 1) M (e + 1) g) (k + 1 + 1)
  rw [z_ell j M hM g hg k n e t hN he] at hm
  have hu : RedP2.red (j + 1) M ((ring M).add (TeichChar.psi (j + 1) M (e + 1) g) ((ring M).neg (ring M).one)) ≠ (ring (j + 1 + 1)).zero := by
    rw [RedP2.red_add (j + 1) M (j + 1 + 1 + 1) hM, TeichChar.red_neg (j + 1) M hM, RedP2.red_one (j + 1) M (j + 1 + 1 + 1) hM,
      TeichChar.red_psi (j + 1) M hpr hM (e + 1) g]
    intro h0
    apply small_ne_one j g hg (e + 1) (Nat.zero_lt_succ e) hlt
    calc pw (ring (j + 1 + 1)) g (e + 1)
        = (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).add (pw (ring (j + 1 + 1)) g (e + 1)) ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
            (ring (j + 1 + 1)).one := by lib_ring
      _ = (ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero (ring (j + 1 + 1)).one := by rw [h0]
      _ = (ring (j + 1 + 1)).one := by lib_ring
  apply TeichChar.unit_of j M hpr hM _ hu
  calc (ring M).mul (CycChar.gs (ring M) (TeichChar.psi (j + 1) M (e + 1) g) (k + 1 + 1))
        ((ring M).add (TeichChar.psi (j + 1) M (e + 1) g) ((ring M).neg (ring M).one))
      = (ring M).mul ((ring M).add (TeichChar.psi (j + 1) M (e + 1) g) ((ring M).neg (ring M).one))
          (CycChar.gs (ring M) (TeichChar.psi (j + 1) M (e + 1) g) (k + 1 + 1)) := by lib_ring
    _ = (ring M).add (ring M).one ((ring M).neg (ring M).one) := hm
    _ = (ring M).mul (ring M).zero ((ring M).add (TeichChar.psi (j + 1) M (e + 1) g) ((ring M).neg (ring M).one)) := by lib_ring

/-- **ψ(x) = [χ(x)]** in ℤ[ζ_ℓ]. -/
theorem psi_q (k : Nat) (x : Zp (j + 1 + 1)) :
    CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x =
      CycRing.qmap LibInt.intR (k + 1) (CycPrim.chi (k + 1) j g x) := by
  unfold CycChar.psi CycPrim.chi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, ite_pos' _ _ hx]
    exact (CycRing.qmap_zero LibInt.intR (k + 1)).symm
  · rw [ite_neg' _ _ hx, ite_neg' _ _ hx, CycUnit.u_pow, CycUnit.nsm_mk]
    rfl

include hpr hM hg in
/-- **ι₂(ψ(x)) = ψ_(e+1)(x)**, the Teichmüller character. -/
theorem ev_psi (k n e t : Nat) (hN : j + 1 + 1 = (k + 1 + 1) * n) (he : e + 1 = t * n) (hlt : e + 1 < j + 1 + 1)
    (x : Zp (j + 1 + 1)) :
    CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x) =
      TeichChar.psi (j + 1) M (e + 1) x := by
  rw [psi_q j g k x, CycEval.ev_q (ring M) (k + 1) _ (z_ell j M hM g hg k n e t hN he) (gs_z j M hpr hM g hg k n e t hN he hlt),
    CycEis.phz_chi (ring M) j g hpr hg (k + 1) _ (z_ell j M hM g hg k n e t hN he) x]
  unfold CycChar.psi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, hx]
    exact (TeichChar.psi_zero (j + 1) M e).symm
  · rw [ite_neg' _ _ hx, ← TeichChar.psi_pw (j + 1) M hM (e + 1) g, (DLogF.dlog_spec (j + 1) hpr g hg x hx).1]

include hpr hM hg in
/-- **J(ψ, ψ) ∈ ℤ[ζ_ℓ] lies in P_t and not in P_t²** (2t + 1 ≤ ℓ, e + 1 = tn). -/
theorem cyc_exact (k n e t : Nat) (hN : j + 1 + 1 = (k + 1 + 1) * n) (he : e + 1 = t * n) (ht : 2 * t + 1 ≤ k + 1 + 1)
    (hn : 1 ≤ n) :
    RedP2.red (j + 1) M (CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))
          (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))))) = (ring (j + 1 + 1)).zero ∧
      CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))
          (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))) ≠ (ring M).zero := by
  have hb : (2 * t + 1) * n ≤ (k + 1 + 1) * n := Nat.mul_le_mul_right n ht
  have hb2 : e + 1 + (e + 1) + n ≤ j + 1 + 1 := by
    rw [hN, show e + 1 + (e + 1) + n = (2 * t + 1) * n by rw [he]; lib_nat]
    exact hb
  have he2 : e + 1 + (e + 1) ≤ j + 1 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hn (e + 1 + (e + 1))) hb2)
  have hlt1 : e + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right (e + 1) (e + 1)) he2)
  have hlt2 : e + 1 + (e + 1) < j + 1 + 1 := Nat.lt_succ_of_le he2
  have hz := z_ell j M hM g hg k n e t hN he
  have hs := gs_z j M hpr hM g hg k n e t hN he hlt1
  have hJ : CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
      (J2 (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))) =
      J2 (ring M) j (TeichChar.psi (j + 1) M (e + 1)) (TeichChar.psi (j + 1) M (e + 1)) := by
    rw [JprHom.j2_map (CycRing.cyc LibInt.intR (k + 1)) (ring M) _ j (CycEval.ev_add (ring M) (k + 1) _)
      (CycEval.ev_zero (ring M) (k + 1) _) (CycEval.ev_mul (ring M) (k + 1) _ hz hs)]
    exact EisBridge.j2_congr (ring M) j _ _ _ _ (ev_psi j M hpr hM g hg k n e t hN he hlt1) (ev_psi j M hpr hM g hg k n e t hN he hlt1)
  have hg2 : pw (ring (j + 1 + 1)) g (e + 1 + (e + 1)) ≠ (ring (j + 1 + 1)).one :=
    small_ne_one j g hg _ (Nat.zero_lt_succ _) hlt2
  have hg3 : pw (ring (j + 1 + 1)) g ((e + 1 + (e + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one := fun h3 => hg2 (
    calc pw (ring (j + 1 + 1)) g (e + 1 + (e + 1))
        = (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) g ((e + 1 + (e + 1)) * (j + 1))) (pw (ring (j + 1 + 1)) g (e + 1 + (e + 1))) := by
          rw [h3]; lib_ring
      _ = pw (ring (j + 1 + 1)) g ((e + 1 + (e + 1)) * (j + 1) + (e + 1 + (e + 1))) := (HasseCM.pw_add' _ _ _ _).symm
      _ = pw (ring (j + 1 + 1)) g ((j + 1 + 1) * (e + 1 + (e + 1))) := by
          rw [show (e + 1 + (e + 1)) * (j + 1) + (e + 1 + (e + 1)) = (j + 1 + 1) * (e + 1 + (e + 1)) by lib_nat]
      _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (j + 1 + 1)) (e + 1 + (e + 1)) := (TwoPower.pwpow _ _ _ _).symm
      _ = (ring (j + 1 + 1)).one := by rw [hg.1]; exact NthEis.pw_one _ _)
  rw [hJ]
  exact TeichChar.jac_teich j M hpr hM e he2 g (PrimJC.g_ne_zero (j + 1) g hg)
    (small_ne_one j g hg (e + 1) (Nat.zero_lt_succ e) hlt1) hg2 hg3

end CycExact

#print axioms CycExact.small_ne_one
#print axioms CycExact.z_ell
#print axioms CycExact.gs_z
#print axioms CycExact.psi_q
#print axioms CycExact.ev_psi
#print axioms CycExact.cyc_exact
