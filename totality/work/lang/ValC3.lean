/-
  lang/ValC3 — T49/T54 (step 11): **each factor of A at the prime P_c**, c = c' + 1 < ℓ = kk + 2, p − 1 = ℓ(n' + 1).
  ι_(N,c) = φ_z at z = ψ_(n c)(g) (z^ℓ = 1); for a factor J(χ^(a+1), χ) write c(a + 1) = (r' + 1) + qℓ (0 < r' + 1 < ℓ):
    add_lc        n + m = n + k ⇒ m = k                         (by hand; the core lemma is avoided)
    le_ex         a ≤ b ⇒ ∃ d, a + d = b
    psiN_perq     ψ_(e + 1 + q(p − 1)) = ψ_(e + 1)
    hz_c          z^ℓ = 1
    img_c         ι_(N,c) J(χ^(a+1), χ) = J(ψ_(n(r'+1)), ψ_(nc))
    fac_small     r' + 1 + c < ℓ  ⇒ ι_(N,c) J(χ^(a+1), χ) = P·u, red u ≠ 0
    fac_big       r' + 1 + c ≥ ℓ  ⇒ red ι_(N,c) J(χ^(a+1), χ) ≠ 0
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ValC1
import lang.ValC2

namespace ValC3

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem add_lc : ∀ n m k : Nat, n + m = n + k → m = k
  | 0, m, k, h => calc m = 0 + m := by lib_nat
      _ = 0 + k := h
      _ = k := by lib_nat
  | n + 1, m, k, h => add_lc n m k (Nat.succ.inj (calc n + m + 1 = n + 1 + m := by lib_nat
      _ = n + 1 + k := h
      _ = n + k + 1 := by lib_nat))

theorem le_ex {a b : Nat} (h : a ≤ b) : ∃ d, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
  (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)

include hk hN0 hpr in
theorem psiN_perq (e : Nat) (x : Zp (j + 1 + 1)) : ∀ q,
    TeichN.psiN (j + 1) M (N'' + 1) (e + 1 + q * (j + 1 + 1)) x = TeichN.psiN (j + 1) M (N'' + 1) (e + 1) x
  | 0 => by rw [show e + 1 + 0 * (j + 1 + 1) = e + 1 by lib_nat]
  | q + 1 => by
    rw [show e + 1 + (q + 1) * (j + 1 + 1) = (e + q * (j + 1 + 1)) + 1 + (j + 1 + 1) by lib_nat,
      ValC1.psiN_per j M k N'' hk hN0 hpr (e + q * (j + 1 + 1)) x,
      show e + q * (j + 1 + 1) + 1 = e + 1 + q * (j + 1 + 1) by lib_nat]
    exact psiN_perq e x q

variable (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hk hN0 hg in
/-- **z = ψ_(nc)(g) is an ℓ-th root of unity**. -/
theorem hz_c (kk n' c' e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1)) :
    pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g) (kk + 1 + 1) = (ring M).one := by
  rw [ValA1.psiN_exp, show (e + 1) * (kk + 1 + 1) = 1 * ((j + 1 + 1) * (c' + 1)) by rw [he, hN]; lib_nat,
    ← ValA1.psiN_exp, ← TwoPower.pwpow, ← ValA1.psiN_pw j M k (N'' + 1) hk hN0 1 g (j + 1 + 1), hg.1, ValA1.psiN_one]
  exact NthEis.pw_one _ _

include hk hN0 hpr hg in
/-- **ι_(N,c) J(χ^(a+1), χ) = J(ψ_(n(r'+1)), ψ_(nc))**. -/
theorem img_c (kk n' c' e a r' q : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1))
    (hr : (c' + 1) * (a + 1) = r' + 1 + q * (kk + 1 + 1)) :
    CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (a + 1))
          (CycPrim.chi (kk + 1) j g)) =
      J2 (ring M) j (TeichN.psiN (j + 1) M (N'' + 1) (n' * (r' + 1) + r' + 1))
        (TeichN.psiN (j + 1) M (N'' + 1) (n' * (c' + 1) + c' + 1)) := by
  have hz := hz_c j M k N'' hk hN0 g hg kk n' c' e hN he
  rw [CycAP1.j2_chi1 kk j g (a + 1), ValA1.jac_imageN j M k (N'' + 1) hk hN0 g hpr hg kk e (a + 1) 1 hz]
  have h1 : (e + 1) * (a + 1) = n' * (r' + 1) + r' + 1 + q * (j + 1 + 1) := by
    rw [he, hN, show (n' + 1) * (c' + 1) * (a + 1) = (n' + 1) * ((c' + 1) * (a + 1)) by lib_nat, hr]
    lib_nat
  have h2 : (e + 1) * 1 = n' * (c' + 1) + c' + 1 := by rw [he]; lib_nat
  rw [h1, h2]
  exact EisBridge.j2_congr _ j _ _ _ _ (fun x => psiN_perq j M k N'' hk hN0 hpr (n' * (r' + 1) + r') x q) (fun _ => rfl)

include hk hk₂ hM₂ hN0 hpr hg in
/-- **a factor with r' + 1 + c < ℓ has valuation one at P_c**. -/
theorem fac_small (kk n' c' e a r' q : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1))
    (hr : (c' + 1) * (a + 1) = r' + 1 + q * (kk + 1 + 1)) (hs : r' + 1 + (c' + 1) + 1 ≤ kk + 1 + 1) :
    ∃ u, CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (a + 1))
          (CycPrim.chi (kk + 1) j g)) = (ring M).mul (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) u ∧
      RedP2.red (j + 1) M u ≠ (ring (j + 1 + 1)).zero := by
  rw [img_c j M k N'' hk hN0 hpr g hg kk n' c' e a r' q hN he hr]
  -- sizes: (n'+1)(r'+1+c'+1) + (n'+1) ≤ (n'+1)(kk+2) = p − 1
  have hb : (r' + 1 + (c' + 1) + 1) * (n' + 1) ≤ (kk + 1 + 1) * (n' + 1) := Nat.mul_le_mul_right (n' + 1) hs
  have hb2 : n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1) + 1 ≤ j + 1 + 1 := by
    rw [hN]
    exact Nat.le_trans (by
      rw [show (r' + 1 + (c' + 1) + 1) * (n' + 1) = n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1) + 1 + n' by lib_nat]
      exact Nat.le_add_right _ n') hb
  have he2 : n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1) ≤ j + 1 := Nat.le_of_succ_le_succ hb2
  have hlt2 : n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1) < j + 1 + 1 := Nat.lt_succ_of_le he2
  have hlta : n' * (r' + 1) + r' + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) he2)
  have hltb : n' * (c' + 1) + c' + 1 < j + 1 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) he2)
  have hg2 := CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hlt2
  have hg3 : pw (ring (j + 1 + 1)) g ((n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) * (j + 1)) ≠ (ring (j + 1 + 1)).one :=
    fun h3 => hg2 (
    calc pw (ring (j + 1 + 1)) g (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1))
        = (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) g ((n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) * (j + 1)))
            (pw (ring (j + 1 + 1)) g (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1))) := by rw [h3]; lib_ring
      _ = pw (ring (j + 1 + 1)) g ((n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) * (j + 1) +
            (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1))) := (HasseCM.pw_add' _ _ _ _).symm
      _ = pw (ring (j + 1 + 1)) g ((j + 1 + 1) * (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1))) := by
          rw [show (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) * (j + 1) +
            (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) =
            (j + 1 + 1) * (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) by lib_nat]
      _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (j + 1 + 1)) (n' * (r' + 1) + r' + 1 + (n' * (c' + 1) + c' + 1)) :=
          (TwoPower.pwpow _ _ _ _).symm
      _ = (ring (j + 1 + 1)).one := by rw [hg.1]; exact NthEis.pw_one _ _)
  exact ValC1.teich_val1 j M J₂ k₂ N'' hk₂ hM₂ hpr (n' * (r' + 1) + r') (n' * (c' + 1) + c') he2 g
    (PrimJC.g_ne_zero (j + 1) g hg) (CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hlta)
    (CycExact.small_ne_one j g hg _ (Nat.zero_lt_succ _) hltb) hg2 hg3

include hk hN0 hpr hg in
/-- **a factor with r' + 1 + c ≥ ℓ is a unit at P_c**. -/
theorem fac_big (kk n' c' e a r' q : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1))
    (hr : (c' + 1) * (a + 1) = r' + 1 + q * (kk + 1 + 1)) (hrl : r' + 1 + 1 ≤ kk + 1 + 1) (hcl : c' + 1 + 1 ≤ kk + 1 + 1)
    (hbg : kk + 1 + 1 ≤ r' + 1 + (c' + 1)) :
    RedP2.red (j + 1) M (CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (a + 1))
          (CycPrim.chi (kk + 1) j g))) ≠ (ring (j + 1 + 1)).zero := by
  rw [img_c j M k N'' hk hN0 hpr g hg kk n' c' e a r' q hN he hr]
  obtain ⟨κ, hκ⟩ := le_ex (Nat.le_of_succ_le hrl)
  obtain ⟨μ, hμ⟩ := le_ex (show r' + 1 + κ ≤ r' + 1 + (c' + 1) by rw [hκ]; exact hbg)
  rw [show n' * (r' + 1) + r' + 1 = (r' + 1) * (n' + 1) by lib_nat, show n' * (c' + 1) + c' + 1 = (κ + μ) * (n' + 1) by
    rw [show κ + μ = c' + 1 from add_lc (r' + 1) (κ + μ) (c' + 1) (by rw [← hμ]; lib_nat)]; lib_nat]
  exact ValC2.teich_unit j M k (N'' + 1) hk hpr (r' + 1) κ μ (n' + 1) (hN.trans (by rw [hκ]))
    (Nat.succ_le_succ (Nat.zero_le r')) (by rw [show κ + μ = c' + 1 from add_lc (r' + 1) (κ + μ) (c' + 1) (by rw [← hμ]; lib_nat), hκ]; exact hcl)
    (Nat.succ_le_succ (Nat.zero_le n'))

end ValC3

#print axioms ValC3.add_lc
#print axioms ValC3.le_ex
#print axioms ValC3.psiN_perq
#print axioms ValC3.hz_c
#print axioms ValC3.img_c
#print axioms ValC3.fac_small
#print axioms ValC3.fac_big
