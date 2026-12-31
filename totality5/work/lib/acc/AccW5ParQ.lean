/-
  lib/acc/AccW5ParQ.lean — T46 shared library, P vs NP cell 5' (round 1604, route F12 for prime powers): a W5 circuit
  of ACC gates of modulus q = (k+1)^J (q ≥ 2) gives a parity formula in the shape of Smolensky's bound for prime-power
  moduli (AccTPpSize.smol_lowerPpw): all MOD gates of modulus (k+1)^J, AND/OR fan-in ≤ K for some K ≥ J, 2,
  depth ≤ 1 + 3D and node count ≤ 3 (18 q³ (W + 1))^D, computing the parity of x 0, …, x (m + 1) (w5_parFq).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircQ3
import lib.acc.AccW5ParF

namespace LibAccW5ParQ
open Found.Pnp815 LibMod LibAccGateAF LibAccCircQ LibAccCircQ2 LibAccCircQ3 LibAccW5ParF
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Lit (dr)
open LibAccW5Dfa (run dfa_comp)
open LibAccTPp (ModPpw)
open LibAccEwAF3 (FanK)
open LibAccT9Size (wz)

theorem lit_mpp (k J j : Nat) : ModPpw k J (lit j) := by
  show ModPpw k J (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j))))
  cases Nat.beq (md 2 j) 0 <;> exact True.intro

theorem lit_wz (j : Nat) : wz (lit j) ≤ 2 := by
  show wz (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j)))) ≤ 2
  cases Nat.beq (md 2 j) 0
  · exact Nat.le_refl 2
  · exact Nat.le_succ 1

theorem inp_mp (k J : Nat) : MpQ k J (inpQ lit) := by
  refine ⟨fun r t => ?_, fun t => lit_mpp k J t⟩
  show ModPpw k J (inpE lit r t)
  match r with
  | 0 => exact lit_mpp k J t
  | 1 => exact lit_mpp k J t
  | _ + 2 => exact True.intro

theorem inp_fk (K : Nat) : FkQ K (inpQ lit) := by
  refine ⟨fun r t => ?_, fun t => lit_fk K t⟩
  show FanK K (inpE lit r t)
  match r with
  | 0 => exact lit_fk K t
  | 1 => exact lit_fk K t
  | _ + 2 => exact ⟨Nat.zero_le K, True.intro⟩

theorem inp_dp : DpQ 1 (inpQ lit) := by
  refine ⟨fun r t => ?_, fun t => lit_dp t⟩
  show dpA (inpE lit r t) ≤ 1
  match r with
  | 0 => exact lit_dp t
  | 1 => exact lit_dp t
  | _ + 2 => exact Nat.le_refl 1

theorem inp_wz (K : Nat) : SzQ 3 K (inpQ lit) := by
  intro t _
  refine ⟨fun r => ?_, Nat.le_succ_of_le (lit_wz t)⟩
  show wz (inpE lit r t) ≤ 3
  match r with
  | 0 => exact Nat.succ_le_succ (lit_wz t)
  | 1 => exact Nat.le_succ_of_le (lit_wz t)
  | _ + 2 => exact Nat.le_succ_of_le (Nat.le_succ 1)

/-- **a W5 circuit of modulus (k+1)^J gives a parity formula in Smolensky's shape for prime powers.** -/
theorem w5_parFq (k J m D W : Nat) (hq : 2 ≤ (k + 1) ^ J) (hC : CompG (AccG ((k + 1) ^ J)) (m + 2) D W) :
    ∃ (K : Nat) (F : AF), ModPpw k J F ∧ FanK K F ∧ J ≤ K ∧ 2 ≤ K ∧ dpA F ≤ 1 + 3 * D ∧
      wz F ≤ 3 * (18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J * (W + 1)) ^ D ∧
      ∀ x : Nat → Bool, evA x F = parN x (m + 2) := by
  generalize hQ : (k + 1) ^ J = q at hq hC
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := dfa_comp q hq0 m D W hC pf pf_lt 0 (by decide)
  have ho : 1 < lastK (2 * (m + 2)) C := by rw [h2]; decide
  refine ⟨q + q + 3 + J + rs C, (trQ q C (inpQ lit)).1 1 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hQ]
    exact (mpQ_trQ k J C (inpQ lit) (inp_mp k J)).1 1 1
  · have hK3 : 3 ≤ q + q + 3 + J + rs C := Nat.le_trans (Nat.le_add_left 3 (q + q))
      (Nat.le_trans (Nat.le_add_right _ J) (Nat.le_add_right _ _))
    have hKq : q + q ≤ q + q + 3 + J + rs C := Nat.le_trans (Nat.le_add_right _ 3)
      (Nat.le_trans (Nat.le_add_right _ J) (Nat.le_add_right _ _))
    exact (fkQ_trQ _ q hK3 hKq C (inpQ lit) (rle C _ (Nat.le_add_left _ _)) (inp_fk _)).1 1 1
  · exact Nat.le_trans (Nat.le_add_left J (q + q + 3)) (Nat.le_add_right _ _)
  · exact Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 (q + q)))
      (Nat.le_trans (Nat.le_add_right _ J) (Nat.le_add_right _ _))
  · have hd := (dpQ_trQ q C 1 (inpQ lit) (Nat.le_refl 1) inp_dp).1 1 1
    rw [lenC_len] at hd
    exact Nat.le_trans hd (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h3) 1)
  · have hs := ((wzQ_trQ q hq0 C (2 * (m + 2)) 3 (inpQ lit) h1 (by decide) (inp_wz _)) 1 ho).1 1
    rw [lenC_len] at hs
    have hb : 1 ≤ 18 * q * q * q * (W + 1) := Nat.le_trans (by decide : 1 ≤ 18 * 1 * 1 * 1 * 1)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18 hq0) hq0) hq0)
        (Nat.succ_le_succ (Nat.zero_le W)))
    exact Nat.le_trans hs (Nat.mul_le_mul_left 3 (Nat.le_trans (LibAccSig3Poly.powL
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ h4)) (len C)) (LibAccEwParam.pow_le_exp hb h3)))
  · intro x
    have hc := circ_q q hq (2 * (m + 2)) C h1 h5 x lit (dr x) (lit_ev x) 1 ho
    have e : upG (strip C) (fun t => bI (dr x t)) 1 = bI (Nat.beq 1 (run pf x 0 (m + 2))) := h6 x 1 (by decide)
    rw [hc, e, run_par]
    have hb : ∀ b : Bool, md q (bI (Nat.beq 1 (bI b))) = bI (Nat.beq 1 (bI b)) := fun b =>
      md_of_lt hq0 (Nat.lt_of_le_of_lt (show bI (Nat.beq 1 (bI b)) ≤ 1 by cases b <;> decide)
        (Nat.lt_of_lt_of_le (by decide : 1 < 2) hq))
    rw [hb]
    cases parN x (m + 2) <;> rfl

end LibAccW5ParQ

#print axioms LibAccW5ParQ.lit_mpp
#print axioms LibAccW5ParQ.lit_wz
#print axioms LibAccW5ParQ.inp_mp
#print axioms LibAccW5ParQ.inp_fk
#print axioms LibAccW5ParQ.inp_dp
#print axioms LibAccW5ParQ.inp_wz
#print axioms LibAccW5ParQ.w5_parFq
