/-
  lang/ValC5 — T49/T54 (step 13): **v_(P_c)(A) = ℓ − 1 − c** (Stickelberger's exponents for the primary element).
  The quotient qm counts the wraps of a ↦ ⟨ca⟩, and cnt counts the steps without a wrap:
    rq_uniq       x = r + qL, r < L ⇒ rm x = r, qm x = q
    cnt_qm        cnt m + qm(c(m + 1)) = m
    cnt_closed    cnt (ℓ − 2) + (c − 1) = ℓ − 2
    A_val_all     ι_(N,c)(A) = P^v·U, red U ≠ 0, v + (c − 1) = ℓ − 2       (ℓ prime, 1 ≤ c ≤ ℓ − 1)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.ValC4
import lang.Fp2Count

namespace ValC5

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')
open ValC4 (rm qm cnt rm_spec)

theorem rq_uniq (L x r q : Nat) (hL : 1 ≤ L) (hx : x = r + q * L) (hr : r < L) : rm L x = r ∧ qm L x = q := by
  obtain ⟨h1, h2⟩ := rm_spec L hL x
  obtain ⟨hq, hrr⟩ := Fp2Count.divmod_unique L (qm L x) (rm L x) q r h2 hr (calc
    qm L x * L + rm L x = rm L x + qm L x * L := by lib_nat
    _ = x := h1.symm
    _ = r + q * L := hx
    _ = q * L + r := by lib_nat)
  exact ⟨hrr, hq⟩

variable (L c' : Nat) (hc : c' + 1 + 1 ≤ L)

include hc in
/-- **non-wraps plus wraps**: cnt m + qm(c(m + 1)) = m. -/
theorem cnt_qm : ∀ m, cnt L c' m + qm L ((c' + 1) * (m + 1)) = m
  | 0 => by
    have hL : 1 ≤ L := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hc
    rw [(rq_uniq L ((c' + 1) * (0 + 1)) (c' + 1) 0 hL (by lib_nat) hc).2]
    rfl
  | m + 1 => by
    have hL : 1 ≤ L := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hc
    have ih := cnt_qm m
    obtain ⟨hX, hXl⟩ := rm_spec L hL ((c' + 1) * (m + 1))
    have hY : (c' + 1) * (m + 1 + 1) =
        rm L ((c' + 1) * (m + 1)) + (c' + 1) + qm L ((c' + 1) * (m + 1)) * L :=
      calc (c' + 1) * (m + 1 + 1) = (c' + 1) * (m + 1) + (c' + 1) := by lib_nat
        _ = rm L ((c' + 1) * (m + 1)) + qm L ((c' + 1) * (m + 1)) * L + (c' + 1) := congrArg (· + (c' + 1)) hX
        _ = _ := by lib_nat
    show cnt L c' m + (if rm L ((c' + 1) * (m + 1)) + (c' + 1) + 1 ≤ L then 1 else 0) + qm L ((c' + 1) * (m + 1 + 1)) = m + 1
    by_cases hs : rm L ((c' + 1) * (m + 1)) + (c' + 1) + 1 ≤ L
    · rw [ite_pos' _ _ hs, (rq_uniq L _ _ _ hL hY hs).2]
      exact (show cnt L c' m + 1 + qm L ((c' + 1) * (m + 1)) = cnt L c' m + qm L ((c' + 1) * (m + 1)) + 1 by lib_nat).trans
        (congrArg (· + 1) ih)
    · have hge : L ≤ rm L ((c' + 1) * (m + 1)) + (c' + 1) := match Nat.lt_or_ge (rm L ((c' + 1) * (m + 1)) + (c' + 1)) L with
        | Or.inl h => absurd h hs
        | Or.inr h => h
      obtain ⟨s, hsd⟩ := ValC3.le_ex hge
      have hsl : s < L := match Nat.lt_or_ge s L with
        | Or.inl h => h
        | Or.inr h => (Nat.lt_irrefl (L + L) (Nat.le_trans (Nat.le_succ _)
            (calc L + L + 1 + 1 ≤ L + s + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_left h L))
              _ = rm L ((c' + 1) * (m + 1)) + 1 + (c' + 1 + 1) := by rw [hsd]; lib_nat
              _ ≤ L + L := Nat.add_le_add hXl hc))).elim
      have hY2 : (c' + 1) * (m + 1 + 1) = s + (qm L ((c' + 1) * (m + 1)) + 1) * L := by
        rw [hY, ← hsd]; lib_nat
      rw [ite_neg' _ _ hs, (rq_uniq L _ _ _ hL hY2 hsl).2]
      exact (show cnt L c' m + 0 + (qm L ((c' + 1) * (m + 1)) + 1) = cnt L c' m + qm L ((c' + 1) * (m + 1)) + 1 by lib_nat).trans
        (congrArg (· + 1) ih)

include hc in
/-- **cnt (ℓ − 2) + (c − 1) = ℓ − 2**, i.e. v_(P_c)(A) = ℓ − 1 − c. -/
theorem cnt_closed (kk : Nat) (hL : L = kk + 1 + 1) : cnt L c' kk + c' = kk := by
  have hq := cnt_qm L c' hc kk
  have hc2 : c' ≤ kk := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (show c' + 1 + 1 ≤ kk + 1 + 1 by rw [← hL]; exact hc))
  obtain ⟨d, hd⟩ := ValC3.le_ex hc2
  have hL1 : 1 ≤ L := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hc
  have hx : (c' + 1) * (kk + 1) = (d + 1) + c' * L := by
    rw [hL, ← hd]; lib_nat
  have hdl : d + 1 < L := by
    rw [hL]
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le (show d ≤ kk by rw [← hd]; exact Nat.le_add_left d c'))
  rw [(rq_uniq L _ _ _ hL1 hx hdl).2] at hq
  exact hq

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
  (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hk hk₂ hM₂ hN0 hpr hg in
/-- **v_(P_c)(A) = ℓ − 1 − c for every prime P_c** (ℓ = kk + 2 prime, c = c' + 1 ≤ ℓ − 1). -/
theorem A_val_all (kk n' c' e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * (n' + 1)) (he : e + 1 = (n' + 1) * (c' + 1))
    (hcl : c' + 1 + 1 ≤ kk + 1 + 1) (hl : ∀ d, Dv d (kk + 1 + 1) → d = 1 ∨ d = kk + 1 + 1) :
    ∃ v U, v + c' = kk ∧ CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (EisBridge.AA (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) kk) =
        (ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) v) U ∧
      RedP2.red (j + 1) M U ≠ (ring (j + 1 + 1)).zero := by
  obtain ⟨U, hU, hU0⟩ := ValC4.A_valc j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg kk n' c' e hN he hcl hl
  exact ⟨_, U, cnt_closed (kk + 1 + 1) c' hcl kk rfl, hU, hU0⟩

end ValC5

#print axioms ValC5.rq_uniq
#print axioms ValC5.cnt_qm
#print axioms ValC5.cnt_closed
#print axioms ValC5.A_val_all
