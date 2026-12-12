/-
  lang/CycExactAB — T54 for every factor of A (prime ℓ = k + 2): **J(ψ^a, ψ^b) ∈ ℤ[ζ_ℓ] lies in P_1 exactly once when a + b < ℓ**.
  ι₂ = evaluation at z = ψ_(e+1)(g), e + 1 = n (P_1, CycExact with t = 1); ι₂(ψ(x)^a) = ψ_(n a)(x) (Teichmüller),
  then TeichPair.jac_teich2 with n a = ea + 1, n b = eb + 1.
    ev_pow       ι₂(ψ(x)^a) = ψ_((e+1)a)(x)
    cyc_exact_ab red(ι₂ J(ψ^a, ψ^b)) = 0 and ι₂ J(ψ^a, ψ^b) ≠ 0 in ℤ/p²
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycExact
import lang.TeichPair

namespace CycExactAB

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j M : Nat) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hM : M + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1)) (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hpr hM hg in
theorem ev_pow (k n e : Nat) (hN : j + 1 + 1 = (k + 1 + 1) * n) (he : e + 1 = 1 * n) (hlt : e + 1 < j + 1 + 1) (a : Nat)
    (x : Zp (j + 1 + 1)) :
    CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
        (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) a x) =
      TeichChar.psi (j + 1) M ((e + 1) * a) x := by
  have hz := CycExact.z_ell j M hM g hg k n e 1 hN he
  have hs := CycExact.gs_z j M hpr hM g hg k n e 1 hN he hlt
  show CycEval.ev (ring M) (k + 1) _ (pw (CycRing.cyc LibInt.intR (k + 1)) _ a) = _
  rw [JprHom.map_pw (CycRing.cyc LibInt.intR (k + 1)) (ring M) _ (CycEval.ev_mul (ring M) (k + 1) _ hz hs)
      (CycEval.ev_one (ring M) (k + 1) _ hz hs),
    CycExact.ev_psi j M hpr hM g hg k n e 1 hN he hlt x]
  unfold TeichChar.psi
  exact RootAll.pw_pw (ring M) _ (e + 1) a

include hpr hM hg in
/-- **J(ψ^a, ψ^b) lies in P_1 exactly once** (a + b < ℓ, n a = ea + 1, n b = eb + 1). -/
theorem cyc_exact_ab (k n e a b ea eb : Nat) (hN : j + 1 + 1 = (k + 1 + 1) * n) (he : e + 1 = 1 * n) (hn : 1 ≤ n)
    (hab : a + b + 1 ≤ k + 1 + 1) (hea : (e + 1) * a = ea + 1) (heb : (e + 1) * b = eb + 1) :
    RedP2.red (j + 1) M (CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j
          (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) a)
          (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) b))) =
        (ring (j + 1 + 1)).zero ∧
      CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j
          (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) a)
          (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) b)) ≠
        (ring M).zero := by
  -- sizes: ea + 1 + (eb + 1) = n(a + b) ≤ n(ℓ − 1) = p − 1 − n ≤ p − 2
  have hb : (a + b + 1) * n ≤ (k + 1 + 1) * n := Nat.mul_le_mul_right n hab
  have hb2 : ea + 1 + (eb + 1) + n ≤ j + 1 + 1 := by
    rw [hN, ← hea, ← heb, he, show 1 * n * a + 1 * n * b + n = (a + b + 1) * n by lib_nat]
    exact hb
  have he2 : ea + 1 + (eb + 1) ≤ j + 1 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hn (ea + 1 + (eb + 1))) hb2)
  have hlt2 : ea + 1 + (eb + 1) < j + 1 + 1 := Nat.lt_succ_of_le he2
  have hlta : ea + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right (ea + 1) (eb + 1)) he2)
  have hltb : eb + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left (eb + 1) (ea + 1)) he2)
  have hlte : e + 1 < j + 1 + 1 := by
    rw [he, hN]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (1 * n)) (Nat.le_trans (Nat.add_le_add_left hn (1 * n))
      (Nat.le_trans (Nat.le_add_right (1 * n + n) (k * n)) (Nat.le_of_eq (by lib_nat))))
  have hz := CycExact.z_ell j M hM g hg k n e 1 hN he
  have hs := CycExact.gs_z j M hpr hM g hg k n e 1 hN he hlte
  have hJ : CycEval.ev (ring M) (k + 1) (TeichChar.psi (j + 1) M (e + 1) g)
      (J2 (CycRing.cyc LibInt.intR (k + 1)) j
        (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) a)
        (psp (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) b)) =
      J2 (ring M) j (TeichChar.psi (j + 1) M (ea + 1)) (TeichChar.psi (j + 1) M (eb + 1)) := by
    rw [JprHom.j2_map (CycRing.cyc LibInt.intR (k + 1)) (ring M) _ j (CycEval.ev_add (ring M) (k + 1) _)
      (CycEval.ev_zero (ring M) (k + 1) _) (CycEval.ev_mul (ring M) (k + 1) _ hz hs)]
    exact EisBridge.j2_congr (ring M) j _ _ _ _
      (fun x => (ev_pow j M hpr hM g hg k n e hN he hlte a x).trans (by rw [hea]))
      (fun x => (ev_pow j M hpr hM g hg k n e hN he hlte b x).trans (by rw [heb]))
  have hg2 : pw (ring (j + 1 + 1)) g (ea + 1 + (eb + 1)) ≠ (ring (j + 1 + 1)).one :=
    CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hlt2
  have hg3 : pw (ring (j + 1 + 1)) g ((ea + 1 + (eb + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one := fun h3 => hg2 (
    calc pw (ring (j + 1 + 1)) g (ea + 1 + (eb + 1))
        = (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) g ((ea + 1 + (eb + 1)) * (j + 1))) (pw (ring (j + 1 + 1)) g (ea + 1 + (eb + 1))) := by
          rw [h3]; lib_ring
      _ = pw (ring (j + 1 + 1)) g ((ea + 1 + (eb + 1)) * (j + 1) + (ea + 1 + (eb + 1))) := (HasseCM.pw_add' _ _ _ _).symm
      _ = pw (ring (j + 1 + 1)) g ((j + 1 + 1) * (ea + 1 + (eb + 1))) := by
          rw [show (ea + 1 + (eb + 1)) * (j + 1) + (ea + 1 + (eb + 1)) = (j + 1 + 1) * (ea + 1 + (eb + 1)) by lib_nat]
      _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (j + 1 + 1)) (ea + 1 + (eb + 1)) := (TwoPower.pwpow _ _ _ _).symm
      _ = (ring (j + 1 + 1)).one := by rw [hg.1]; exact NthEis.pw_one _ _)
  rw [hJ]
  exact TeichChar.jac_teich2 j M hpr hM ea eb he2 g (PrimJC.g_ne_zero (j + 1) g hg)
    (CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hlta) (CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hltb) hg2 hg3

end CycExactAB

#print axioms CycExactAB.ev_pow
#print axioms CycExactAB.cyc_exact_ab
