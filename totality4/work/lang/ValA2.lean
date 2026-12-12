/-
  lang/ValA2 — T49/T54 (step 7): **the primary element A ∈ ℤ[C_ℓ] has P_1-valuation exactly ℓ − 2**:
  under ι_N = φ_z : ℤ[C_ℓ] → ℤ/p^N (z = ψ_(N,n)(g), P_1), ι_N(A) = P^(ℓ−2)·U with U a unit modulo p.
    red_comp     reduction to 𝔽_p factors through ℤ/p²
    r_nsm        reduction ℤ/p^N → ℤ/p² sends n·1 to n·1
    fac_val      ι_N J(χ^(a+1), χ) = P·u, red u ≠ 0         (a + 1 ≤ ℓ − 2; TeichPair through RedPN, then ValP.val_one)
  (the product over the ℓ − 2 factors, ι_N(A) = P^(ℓ−2)·U, follows with ValP.val_mul in the next file)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ValA1
import lang.RedPN
import lang.ValP
import lang.TeichPair
import lang.CycAP1
import lang.CycExact

namespace ValA2

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)

include hM₂ in
theorem red_comp (x : Zp M) : RedP2.red (j + 1) M x = RedP2.red (j + 1) (J₂ + 1) (RedP2.red J₂ M x) :=
  Subtype.ext (RedP2.mdmd (j + 1) (J₂ + 1) (j + 1 + 1 + 1) hM₂ x.val).symm

include hk₂ in
theorem r_nsm : ∀ n, RedP2.red J₂ M (nsm (ring M) n (ring M).one) = nsm (ring (J₂ + 1)) n (ring (J₂ + 1)).one
  | 0 => RedP2.red_zero J₂ M k₂ hk₂
  | n + 1 => by
    show RedP2.red J₂ M ((ring M).add (nsm (ring M) n (ring M).one) (ring M).one) = (ring (J₂ + 1)).add _ _
    rw [RedP2.red_add J₂ M k₂ hk₂, r_nsm n, RedP2.red_one J₂ M k₂ hk₂]

variable (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hk hk₂ hM₂ hN0 hpr hg in
/-- **each factor J(χ^(a+1), χ) of A maps to P·(unit)**. -/
theorem fac_val (kk n e a : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * n) (he : e + 1 = n) (hn : 1 ≤ n) (ha : a + 1 ≤ kk) :
    ∃ u, CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (a + 1))
          (CycPrim.chi (kk + 1) j g)) = (ring M).mul (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) u ∧
      RedP2.red (j + 1) M u ≠ (ring (j + 1 + 1)).zero := by
  have hz := ValA1.z_ellN j M k (N'' + 1) hk hN0 g hg kk n e hN he
  have hJ : CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
      (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (a + 1))
        (CycPrim.chi (kk + 1) j g)) =
      J2 (ring M) j (TeichN.psiN (j + 1) M (N'' + 1) (e * (a + 1) + a + 1)) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1)) := by
    rw [CycAP1.j2_chi1 kk j g (a + 1), ValA1.jac_imageN j M k (N'' + 1) hk hN0 g hpr hg kk e (a + 1) 1 hz,
      show (e + 1) * (a + 1) = e * (a + 1) + a + 1 by lib_nat, show (e + 1) * 1 = e + 1 by lib_nat]
  have hr : RedP2.red J₂ M (J2 (ring M) j (TeichN.psiN (j + 1) M (N'' + 1) (e * (a + 1) + a + 1))
      (TeichN.psiN (j + 1) M (N'' + 1) (e + 1))) =
      J2 (ring (J₂ + 1)) j (TeichChar.psi (j + 1) (J₂ + 1) (e * (a + 1) + a + 1)) (TeichChar.psi (j + 1) (J₂ + 1) (e + 1)) := by
    rw [JprHom.j2_map (ring M) (ring (J₂ + 1)) (RedP2.red J₂ M) j (RedP2.red_add J₂ M k₂ hk₂) (RedP2.red_zero J₂ M k₂ hk₂)
      (RedP2.red_mul J₂ M k₂ hk₂)]
    exact EisBridge.j2_congr _ j _ _ _ _ (fun x => RedPN.r_psiN (j + 1) J₂ M k₂ hk₂ hM₂ hpr N'' _ x)
      (fun x => RedPN.r_psiN (j + 1) J₂ M k₂ hk₂ hM₂ hpr N'' _ x)
  -- sizes: (e+1)(a+1) + (e+1) = n(a + 2) ≤ n(ℓ − 1) = p − 1 − n ≤ p − 2
  have hb : (a + 1 + 1 + 1) * n ≤ (kk + 1 + 1) * n := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.succ_le_succ ha))
  have hb2 : e * (a + 1) + a + 1 + (e + 1) + n ≤ j + 1 + 1 := by
    rw [hN, show e * (a + 1) + a + 1 + (e + 1) + n = (e + 1) * (a + 1 + 1) + n by lib_nat, he,
      show n * (a + 1 + 1) + n = (a + 1 + 1 + 1) * n by lib_nat]
    exact hb
  have he2 : e * (a + 1) + a + 1 + (e + 1) ≤ j + 1 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hn _) hb2)
  have hlt2 : e * (a + 1) + a + 1 + (e + 1) < j + 1 + 1 := Nat.lt_succ_of_le he2
  have hlta : e * (a + 1) + a + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ (e + 1)) he2)
  have hltb : e + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left (e + 1) _) he2)
  have hg2 : pw (ring (j + 1 + 1)) g (e * (a + 1) + a + 1 + (e + 1)) ≠ (ring (j + 1 + 1)).one :=
    CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hlt2
  have hg3 : pw (ring (j + 1 + 1)) g ((e * (a + 1) + a + 1 + (e + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one := fun h3 => hg2 (
    calc pw (ring (j + 1 + 1)) g (e * (a + 1) + a + 1 + (e + 1))
        = (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) g ((e * (a + 1) + a + 1 + (e + 1)) * (j + 1)))
            (pw (ring (j + 1 + 1)) g (e * (a + 1) + a + 1 + (e + 1))) := by rw [h3]; lib_ring
      _ = pw (ring (j + 1 + 1)) g ((e * (a + 1) + a + 1 + (e + 1)) * (j + 1) + (e * (a + 1) + a + 1 + (e + 1))) :=
          (HasseCM.pw_add' _ _ _ _).symm
      _ = pw (ring (j + 1 + 1)) g ((j + 1 + 1) * (e * (a + 1) + a + 1 + (e + 1))) := by
          rw [show (e * (a + 1) + a + 1 + (e + 1)) * (j + 1) + (e * (a + 1) + a + 1 + (e + 1)) =
            (j + 1 + 1) * (e * (a + 1) + a + 1 + (e + 1)) by lib_nat]
      _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (j + 1 + 1)) (e * (a + 1) + a + 1 + (e + 1)) := (TwoPower.pwpow _ _ _ _).symm
      _ = (ring (j + 1 + 1)).one := by rw [hg.1]; exact NthEis.pw_one _ _)
  obtain ⟨hred2, hne2⟩ := TeichChar.jac_teich2 j (J₂ + 1) hpr hM₂ (e * (a + 1) + a) e he2 g (PrimJC.g_ne_zero (j + 1) g hg)
    (CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hlta) (CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hltb) hg2 hg3
  rw [hJ]
  apply ValP.val_one (j + 1) M
  · rw [red_comp j M J₂ hM₂, hr]; exact hred2
  · intro s h
    apply hne2
    rw [← hr, h, RedP2.red_mul J₂ M k₂ hk₂, TeichRoot.map_pw (ring M) (ring (J₂ + 1)) (RedP2.red J₂ M)
      (RedP2.red_mul J₂ M k₂ hk₂) (RedP2.red_one J₂ M k₂ hk₂), r_nsm M J₂ k₂ hk₂]
    show (ring (J₂ + 1)).mul ((ring (J₂ + 1)).mul ((ring (J₂ + 1)).mul (ring (J₂ + 1)).one
      (nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one)) (nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one)) _ = _
    rw [show (ring (J₂ + 1)).mul (ring (J₂ + 1)).one (nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one) =
      nsm (ring (J₂ + 1)) (j + 1 + 1 + 1) (ring (J₂ + 1)).one by lib_ring, RedP2.P_sq (j + 1) (J₂ + 1) hM₂]
    lib_ring

end ValA2

#print axioms ValA2.red_comp
#print axioms ValA2.r_nsm
#print axioms ValA2.fac_val
