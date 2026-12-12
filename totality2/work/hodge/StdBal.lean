/-
  hodge/StdBal.lean — T41 cycle 1934 (goal G866a, tool): the Shioda standard character with first entry 1,
    std1 = [1, 1 + q, …, 1 + (d − 1)q, m − d]   (m = d·q, d ≥ 2, q ≥ 2),
  is balanced, in the `bal` form used by the reach closure: std1_bal. The per-unit identity is
  StdGeneral.std_hodge; the bridge rem ↔ % is ESChain.rem_eq_mod, the AP sum is APDouble.tsum_apL.
  Lean 4 core plus hodge/APDouble; no axioms.
-/
import hodge.APDouble

namespace StdBal
open FTAChain FrobChain QRChain ESChain StdGeneral
open ModHand HalfGeneral Indecomp GcdHand APPair APPairIrrGen APPairGen TwistBal UnitMul UnitInv APDouble

theorem len_app1 (L : List Nat) (c : Nat) : (L ++ [c]).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons x L ihL => show (L ++ [c]).length + 1 = L.length + 1 + 1; rw [ihL]

/-- **std(m, d, 1) is balanced.** -/
theorem std1_bal (d'' q' : Nat) (hq : 0 < q') :
    bal ((d'' + 1 + 1) * (q' + 1)) (apL (d'' + 1 + 1) 1 (q' + 1) ++ [(d'' + 1 + 1) * (q' + 1) - (d'' + 1 + 1)]) = true := by
  have hMM : (d'' + 1 + 1) * (q' + 1) = ((d'' + 1) * (q' + 1) + q') + 1 := by lib_nat
  have hM0 : 0 < (d'' + 1 + 1) * (q' + 1) := by rw [hMM]; exact Nat.succ_pos _
  have hdm : (d'' + 1 + 1) ≤ (d'' + 1 + 1) * (q' + 1) := by
    rw [show (d'' + 1 + 1) * (q' + 1) = (d'' + 1 + 1) + (d'' + 1 + 1) * q' by lib_nat]
    exact Nat.le_add_right _ _
  have hcd := GcdHand.sub_add' (d'' + 1 + 1) ((d'' + 1 + 1) * (q' + 1)) hdm
  generalize (d'' + 1 + 1) * (q' + 1) - (d'' + 1 + 1) = c at hcd ⊢
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t htm hp
  have hg := Nat.eq_of_beq_eq_true hp
  have hgd : Nat.gcd t (d'' + 1 + 1) = 1 := unit_d t _ (q' + 1) hg
  have ⟨v, hv⟩ := inverse t d'' hgd
  have ht' : rem ((d'' + 1) + 1) (v * t) = 1 := by rw [rem_eq_mod]; exact hv
  have ⟨s, hs⟩ := decomp ((t * 1) % ((d'' + 1 + 1) * (q' + 1))) (q' + 1) (Nat.succ_pos q')
  generalize hr : ((t * 1) % ((d'' + 1 + 1) * (q' + 1))) % (q' + 1) = r at hs
  have hrq : r < q' + 1 := hr ▸ Nat.mod_lt _ (Nat.succ_pos q')
  have hx : rem ((d'' + 1 + 1) * (q' + 1)) (t * 1) = r + s * (q' + 1) := by
    rw [hMM, rem_eq_mod, ← hMM, hs, Nat.mul_comm (q' + 1) s]
  have hr0 : 0 < r := by
    cases r with
    | succ r' => exact Nat.succ_pos r'
    | zero =>
      exfalso
      have e1 : (t * 1) % ((d'' + 1 + 1) * (q' + 1)) = t := by
        rw [show t * 1 = t by lib_nat]; exact mod_lt' t _ htm
      rw [e1] at hs
      have ⟨cc, hcc⟩ := APPair1.dvd_gcd (q' + 1) t ((d'' + 1 + 1) * (q' + 1))
        ⟨s, by rw [hs]; lib_nat⟩ ⟨d'' + 1 + 1, by lib_nat⟩
      rw [hg] at hcc
      exact APPair1.one_eq_mul (q' + 1) cc hcc (Nat.succ_le_succ hq)
  have hc : rem ((d'' + 1 + 1) * (q' + 1)) (c + (d'' + 1 + 1) * 1) = 0 := by
    rw [show c + (d'' + 1 + 1) * 1 = c + (d'' + 1 + 1) by lib_nat, hcd, hMM, rem_eq_mod]
    have e := add_mod' 0 ((d'' + 1) * (q' + 1) + q' + 1) (Nat.succ_pos _)
    rw [show 0 + ((d'' + 1) * (q' + 1) + q' + 1) = (d'' + 1) * (q' + 1) + q' + 1 by lib_nat] at e
    rw [e]; exact mod_lt' 0 _ (Nat.succ_pos _)
  have std := std_hodge (d'' + 1) q' t v 1 c r s (Nat.succ_pos d'') ht' hc hx hrq hr0
  have hap : tsum ((d'' + 1 + 1) * (q' + 1)) t (apL (d'' + 1 + 1) 1 (q' + 1))
      = sumTo (d'' + 1 + 1) (fun k => rem ((d'' + 1 + 1) * (q' + 1)) (t * (1 + k * (q' + 1)))) := by
    rw [tsum_apL]
    apply sumTo_congr
    intro k
    rw [hMM, rem_eq_mod]
  have hcm : (t * c) % ((d'' + 1 + 1) * (q' + 1)) = rem ((d'' + 1 + 1) * (q' + 1)) (t * c) := by
    rw [hMM, rem_eq_mod]
  show Nat.beq (tsum ((d'' + 1 + 1) * (q' + 1)) t (apL (d'' + 1 + 1) 1 (q' + 1) ++ [c])
      + tsum ((d'' + 1 + 1) * (q' + 1)) t (apL (d'' + 1 + 1) 1 (q' + 1) ++ [c]))
    ((apL (d'' + 1 + 1) 1 (q' + 1) ++ [c]).length * ((d'' + 1 + 1) * (q' + 1))) = true
  rw [len_app1, len_apL, tsum_append, hap]
  show Nat.beq (sumTo (d'' + 1 + 1) (fun k => rem ((d'' + 1 + 1) * (q' + 1)) (t * (1 + k * (q' + 1))))
      + ((t * c) % ((d'' + 1 + 1) * (q' + 1)) + 0)
      + (sumTo (d'' + 1 + 1) (fun k => rem ((d'' + 1 + 1) * (q' + 1)) (t * (1 + k * (q' + 1))))
      + ((t * c) % ((d'' + 1 + 1) * (q' + 1)) + 0)))
    ((d'' + 1 + 1 + 1) * ((d'' + 1 + 1) * (q' + 1))) = true
  rw [hcm]
  generalize sumTo (d'' + 1 + 1) (fun k => rem ((d'' + 1 + 1) * (q' + 1)) (t * (1 + k * (q' + 1)))) = S at std ⊢
  generalize rem ((d'' + 1 + 1) * (q' + 1)) (t * c) = X at std ⊢
  have e : S + (X + 0) + (S + (X + 0)) = (d'' + 1 + 1 + 1) * ((d'' + 1 + 1) * (q' + 1)) := by
    rw [show S + (X + 0) + (S + (X + 0)) = 2 * (S + X) by lib_nat, std] <;> lib_nat
  rw [e]
  exact beq_self _

end StdBal

#print axioms StdBal.len_app1
#print axioms StdBal.std1_bal
