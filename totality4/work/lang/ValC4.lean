/-
  lang/ValC4 — T49/T54 (step 12): **v_(P_c)(A) for every prime P_c**, c = c' + 1 < ℓ = kk + 2, p − 1 = ℓ(n' + 1):
  ℓ prime, ⟨x⟩ = rm ℓ x (remainder by recursion), cnt m = #{a < m : ⟨c(a + 1)⟩ + c < ℓ}:
    rm_spec      x = rm x + qm x · ℓ, rm x < ℓ
    dv_small     ℓ ∤ m for 0 < m < ℓ
    jprc_val     ι_(N,c) ∏_(i ≤ m) J(χ^i, χ) = P^(cnt m)·U, red U ≠ 0
    A_valc       ι_(N,c)(A) = P^(cnt (ℓ − 2))·U, red U ≠ 0             (v_(P_c)(A) = cnt (ℓ − 2))
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ValC3
import lang.ValA3

namespace ValC4

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

/-- remainder and quotient by L, by recursion (no subtraction): x = rm x + qm x · L, rm x < L. -/
def rm (L : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => if rm L x + 1 + 1 ≤ L then rm L x + 1 else 0

def qm (L : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => if rm L x + 1 + 1 ≤ L then qm L x else qm L x + 1

theorem rm_spec (L : Nat) (hL : 1 ≤ L) : ∀ x, x = rm L x + qm L x * L ∧ rm L x + 1 ≤ L
  | 0 => ⟨by show 0 = 0 + 0 * L; lib_nat, hL⟩
  | x + 1 => by
    obtain ⟨h1, h2⟩ := rm_spec L hL x
    by_cases hs : rm L x + 1 + 1 ≤ L
    · show x + 1 = (if rm L x + 1 + 1 ≤ L then rm L x + 1 else 0) + (if rm L x + 1 + 1 ≤ L then qm L x else qm L x + 1) * L ∧
        (if rm L x + 1 + 1 ≤ L then rm L x + 1 else 0) + 1 ≤ L
      rw [ite_pos' _ _ hs, ite_pos' _ _ hs]
      exact ⟨(congrArg (· + 1) h1).trans (by lib_nat), hs⟩
    · have hge : L ≤ rm L x + 1 := match Nat.lt_or_ge (rm L x + 1) L with
        | Or.inl h => absurd h hs
        | Or.inr h => h
      have heq : rm L x + 1 = L := Nat.le_antisymm h2 hge
      show x + 1 = (if rm L x + 1 + 1 ≤ L then rm L x + 1 else 0) + (if rm L x + 1 + 1 ≤ L then qm L x else qm L x + 1) * L ∧
        (if rm L x + 1 + 1 ≤ L then rm L x + 1 else 0) + 1 ≤ L
      rw [ite_neg' _ _ hs, ite_neg' _ _ hs]
      refine ⟨?_, hL⟩
      calc x + 1 = rm L x + qm L x * L + 1 := congrArg (· + 1) h1
        _ = (rm L x + 1) + qm L x * L := by lib_nat
        _ = L + qm L x * L := by rw [heq]
        _ = 0 + (qm L x + 1) * L := by lib_nat

theorem dv_small (L m : Nat) (h0 : 1 ≤ m) (hm : m + 1 ≤ L) (hd : Dv L m) : False := by
  obtain ⟨q, hq⟩ := hd
  cases q with
  | zero =>
    have h : m = 0 := hq.trans (by lib_nat)
    rw [h] at h0
    exact Nat.not_succ_le_zero 0 h0
  | succ q =>
    have h : L ≤ m := by
      rw [hq, show (q + 1) * L = q * L + L by lib_nat]
      exact Nat.le_add_left L (q * L)
    exact Nat.lt_irrefl m (Nat.le_trans hm h)

/-- cnt m = #{a < m : ⟨c(a + 1)⟩ + c < L}. -/
def cnt (L c' : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cnt L c' m + (if rm L ((c' + 1) * (m + 1)) + (c' + 1) + 1 ≤ L then 1 else 0)

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
  (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hk hk₂ hM₂ hN0 hpr hg in
/-- **ι_(N,c) ∏_(i ≤ m) J(χ^i, χ) = P^(cnt m)·U**. -/
theorem jprc_val (kk n' c' e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1))
    (hcl : c' + 1 + 1 ≤ kk + 1 + 1) (hl : ∀ d, Dv d (kk + 1 + 1) → d = 1 ∨ d = kk + 1 + 1) :
    ∀ m, m ≤ kk → ∃ U, CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) m) =
        (ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (cnt (kk + 1 + 1) c' m)) U ∧
      RedP2.red (j + 1) M U ≠ (ring (j + 1 + 1)).zero
  | 0, _ => ⟨(ring M).one, by
      show CycEis.phz (ring M) (kk + 1) _ (gring LibInt.intR (kk + 1)).one = (ring M).mul (ring M).one (ring M).one
      rw [CycEis.phz_one]; lib_ring,
      by rw [RedP2.red_one (j + 1) M k hk]; exact PowerSum.one_ne_zero' (j + 1)⟩
  | m + 1, hm => by
    have hz := ValC3.hz_c j M k N'' hk hN0 g hg kk n' c' e hN he
    obtain ⟨U, hU, hU0⟩ := jprc_val kk n' c' e hN he hcl hl m (Nat.le_trans (Nat.le_succ m) hm)
    obtain ⟨hX, hXl⟩ := rm_spec (kk + 1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) ((c' + 1) * (m + 1))
    obtain ⟨r', hr'⟩ : ∃ r', rm (kk + 1 + 1) ((c' + 1) * (m + 1)) = r' + 1 := by
      cases h : rm (kk + 1 + 1) ((c' + 1) * (m + 1)) with
      | zero =>
        have hd : Dv (kk + 1 + 1) ((c' + 1) * (m + 1)) := ⟨qm (kk + 1 + 1) ((c' + 1) * (m + 1)), by
          rw [h] at hX; exact hX.trans (by lib_nat)⟩
        cases euclid_core kk c' (m + 1) hl hd with
        | inl h1 => exact (dv_small (kk + 1 + 1) (c' + 1) (Nat.succ_le_succ (Nat.zero_le c')) hcl h1).elim
        | inr h1 => exact (dv_small (kk + 1 + 1) (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
            (Nat.le_trans (Nat.succ_le_succ hm) (Nat.le_succ _)) h1).elim
      | succ r' => exact ⟨r', rfl⟩
    have hr : (c' + 1) * (m + 1) = r' + 1 + qm (kk + 1 + 1) ((c' + 1) * (m + 1)) * (kk + 1 + 1) := by
      rw [← hr']; exact hX
    have hrl : r' + 1 + 1 ≤ kk + 1 + 1 := by rw [← hr']; exact hXl
    have hstep : CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (m + 1)) =
        (ring M).mul (CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
          (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) m))
          (CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
            (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (m + 1))
              (CycPrim.chi (kk + 1) j g))) :=
      CycEis.phz_mul (ring M) (kk + 1) _ hz _ _
    by_cases hs : rm (kk + 1 + 1) ((c' + 1) * (m + 1)) + (c' + 1) + 1 ≤ kk + 1 + 1
    · have hs' : r' + 1 + (c' + 1) + 1 ≤ kk + 1 + 1 := by rw [← hr']; exact hs
      obtain ⟨u, hu, hu0⟩ := ValC3.fac_small j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg kk n' c' e m r' _ hN he hr hs'
      obtain ⟨hprod, hred⟩ := ValP.val_mul (j + 1) M k hk hpr (cnt (kk + 1 + 1) c' m) 1 U u hU0 hu0
      refine ⟨(ring M).mul U u, ?_, hred⟩
      rw [show cnt (kk + 1 + 1) c' (m + 1) = cnt (kk + 1 + 1) c' m + 1 from
        congrArg (cnt (kk + 1 + 1) c' m + ·) (ite_pos' _ _ hs), hstep, hU, hu, ← hprod]
      show _ = (ring M).mul ((ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) _) U)
        ((ring M).mul ((ring M).mul (ring M).one (nsm (ring M) (j + 1 + 1 + 1) (ring M).one)) u)
      lib_ring
    · have hbg : kk + 1 + 1 ≤ r' + 1 + (c' + 1) := match Nat.lt_or_ge (r' + 1 + (c' + 1)) (kk + 1 + 1) with
        | Or.inl h => absurd (show rm (kk + 1 + 1) ((c' + 1) * (m + 1)) + (c' + 1) + 1 ≤ kk + 1 + 1 by rw [hr']; exact h) hs
        | Or.inr h => h
      have hw := ValC3.fac_big j M k N'' hk hN0 hpr g hg kk n' c' e m r' _ hN he hr hrl hcl hbg
      obtain ⟨hprod, hred⟩ := ValP.val_mul (j + 1) M k hk hpr (cnt (kk + 1 + 1) c' m) 0 U _ hU0 hw
      refine ⟨_, ?_, hred⟩
      rw [show cnt (kk + 1 + 1) c' (m + 1) = cnt (kk + 1 + 1) c' m + 0 from
        congrArg (cnt (kk + 1 + 1) c' m + ·) (ite_neg' _ _ hs), hstep, hU, ← hprod]
      show _ = (ring M).mul ((ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) _) U)
        ((ring M).mul (ring M).one _)
      lib_ring

include hk hk₂ hM₂ hN0 hpr hg in
/-- **ι_(N,c)(A) = P^(cnt (ℓ − 2))·U with U a unit modulo p**: v_(P_c)(A) = #{a ≤ ℓ − 2 : ⟨ca⟩ + c < ℓ}. -/
theorem A_valc (kk n' c' e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1))
    (hcl : c' + 1 + 1 ≤ kk + 1 + 1) (hl : ∀ d, Dv d (kk + 1 + 1) → d = 1 ∨ d = kk + 1 + 1) :
    ∃ U, CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (EisBridge.AA (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) kk) =
        (ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (cnt (kk + 1 + 1) c' kk)) U ∧
      RedP2.red (j + 1) M U ≠ (ring (j + 1 + 1)).zero := by
  have hz := ValC3.hz_c j M k N'' hk hN0 g hg kk n' c' e hN he
  obtain ⟨U, hU, hU0⟩ := jprc_val j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg kk n' c' e hN he hcl hl kk (Nat.le_refl kk)
  have hy : iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ≠ (ring (j + 1 + 1)).zero := fun h => by
    have := CharSumGen.iv_mul j hpr _ (PrimA.neg_one_ne j)
    rw [h] at this
    exact PowerSum.one_ne_zero' (j + 1) (this.symm.trans (by lib_ring))
  have hw : RedP2.red (j + 1) M (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))
      ≠ (ring (j + 1 + 1)).zero := by
    rw [TeichN.red_psiN (j + 1) M k hk hpr]
    exact DLog.pw_ne_zero (j + 1) hpr _ hy _
  refine ⟨(ring M).mul U (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))), ?_, ?_⟩
  · show CycEis.phz (ring M) (kk + 1) _ ((gring LibInt.intR (kk + 1)).mul (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) kk)
      (CycPrim.chi (kk + 1) j g (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) = _
    rw [CycEis.phz_mul (ring M) (kk + 1) _ hz, hU, ValA1.phz_chiN j M k (N'' + 1) hk hN0 g hpr hg kk e hz]
    lib_ring
  · intro h0
    rw [RedP2.red_mul (j + 1) M k hk] at h0
    cases ZMod.nozd (j + 1) hpr _ _ h0 with
    | inl h => exact hU0 h
    | inr h => exact hw h

end ValC4

#print axioms ValC4.rm_spec
#print axioms ValC4.dv_small
#print axioms ValC4.jprc_val
#print axioms ValC4.A_valc
