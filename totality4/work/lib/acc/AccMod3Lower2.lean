/-
  lib/acc/AccMod3Lower2.lean — T46 shared library, P vs NP cell 5' (round 1632, mod3_lower2): **Smolensky's lower
  bound for MOD_3 residues against formulas with MOD 2 gates**, the characteristic-2 case that AccModqLower (odd p)
  leaves out. If AF formulas F 0, F 1, F 2 with only MOD 2 gates, fan-in <= K, depth <= h' and size <= Sz compute
  the residue indicators [|y| = r (mod 3)] on 2m bits, then 2^t <= 4 * (3 * Sz) whenever
  16 ((t^h' + 2)^2) <= 3m + 1 (mod3_lower2). The three approximations of AccF2RS.rs_f2 are combined over F_4 with
  weights 1, w, w^2 into a function of F_4-degree t^h' that equals w^{|y|} (zv_full, sel3) off the union of the error
  sets; AccSmol4.smol_count4 with AccMonos4.len_monos_le bounds the rest, and AccFpLower.lower_of_bound finishes.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2RS
import lib.acc.AccF2Tm
import lib.acc.AccMonos4
import lib.acc.AccModqLower

namespace LibAccMod3Lower2
open Found.Pnp815 LibMod LibAccF3Par LibAccEwAF2 LibAccEwAF3 LibAccSmallBias LibAccRSCount LibAccFpAp LibAccFpRS
  LibAccFpLower LibAccEwSplit LibAccUnionL LibAccF2Deg LibAccF2Gates LibAccF2RS LibAccF2Tm LibAccZBasis4 LibAccSmol4 LibAccMonos4 LibAccYCoef

theorem pw_succ4 : ∀ k : Nat, LibAccF4.pw (k + 1) = LibAccF4.mul .w (LibAccF4.pw k)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => pw_succ4 k

/-- **w^{|y|} is the full basis element.** -/
theorem zv_full : ∀ y : List Bool, zv .w2 (LibAccAnfDeg3.full y.length) y = LibAccF4.pw (LibAccModqTarget.cntB y)
  | [] => rfl
  | b :: y => by
    show LibAccF4.mul (LibAccF4.add .o (LibAccF4.mul .w2 (LibAccF4.bf b))) (zv .w2 (LibAccAnfDeg3.full y.length) y) =
      LibAccF4.pw (cond b (LibAccModqTarget.cntB y + 1) (LibAccModqTarget.cntB y))
    rw [zv_full y]
    cases b with
    | false =>
      show _ = LibAccF4.pw (LibAccModqTarget.cntB y)
      generalize LibAccF4.pw (LibAccModqTarget.cntB y) = v; cases v <;> rfl
    | true =>
      show _ = LibAccF4.pw (LibAccModqTarget.cntB y + 1)
      rw [pw_succ4]
      generalize LibAccF4.pw (LibAccModqTarget.cntB y) = v; cases v <;> rfl

theorem md3_lt (c : Nat) : c < 3 → md 3 c = c := fun h => md_of_lt (Nat.succ_pos 2) h

/-- the power is periodic modulo 3. -/
theorem pw_md : ∀ c : Nat, LibAccF4.pw c = LibAccF4.pw (md 3 c)
  | 0 => by rw [md3_lt 0 (by decide)]
  | 1 => by rw [md3_lt 1 (by decide)]
  | 2 => by rw [md3_lt 2 (by decide)]
  | c + 3 => by
    show LibAccF4.pw c = LibAccF4.pw (md 3 (c + 3 * 1))
    rw [md_add_mul (Nat.succ_pos 2) c 1]
    exact pw_md c

/-- the weighted residue indicators give the power. -/
theorem sel3 : ∀ c : Nat, c < 3 →
    LibAccF4.add (LibAccF4.bf (Nat.beq c 0)) (LibAccF4.add (LibAccF4.mul .w (LibAccF4.bf (Nat.beq c 1)))
      (LibAccF4.mul .w2 (LibAccF4.bf (Nat.beq c 2)))) = LibAccF4.pw c
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | c + 3, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero c)

theorem and3 {a b c : Bool} (h : (a && (b && c)) = true) : a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨rfl, rfl, rfl⟩ | exact Bool.noConfusion h

theorem bad3 (a0 e0 a1 e1 a2 e2 : Bool) :
    ib (!((!(xor a0 e0)) && ((!(xor a1 e1)) && (!(xor a2 e2))))) ≤ ib (xor a0 e0) + (ib (xor a1 e1) + ib (xor a2 e2)) := by
  cases a0 <;> cases e0 <;> cases a1 <;> cases e1 <;> cases a2 <;> cases e2 <;> decide

theorem deg2_scale {ell d : Nat} {g : List Bool → LibAccF4.F4} (c : LibAccF4.F4) (h : Deg2 ell d g) :
    Deg2 ell d (fun y => LibAccF4.mul c (g y)) := by
  have h2 := deg2_mul (deg2_const ell c) h
  rw [Nat.zero_add] at h2
  exact h2

/-- **Smolensky over F_4: the MOD_3 residues need size >= 2^t / 12 for formulas with MOD 2 gates.** -/
theorem mod3_lower2 (m K t h' Sz : Nat) (ht : 1 ≤ t) (F : Nat → AF)
    (hm : ∀ r, r < 3 → ModPp 2 (F r)) (hK : ∀ r, r < 3 → FanK K (F r)) (hd : ∀ r, r < 3 → dpA (F r) ≤ h')
    (hs : ∀ r, r < 3 → szA (F r) ≤ Sz)
    (hF : ∀ r, r < 3 → ∀ y, y.length = m + m → evA (asgB y) (F r) = Nat.beq (md 3 (LibAccModqTarget.cntB y)) r)
    (hD : 16 * ((t ^ h' + 1 + 1) * (t ^ h' + 1 + 1)) ≤ 3 * m + 1) :
    2 ^ t ≤ 4 * (3 * Sz) := by
  obtain ⟨τ0, _, d0, e0⟩ := rs_f2 (m + m) K t ht (F 0) (hm 0 (by decide)) (hK 0 (by decide))
  obtain ⟨τ1, _, d1, e1⟩ := rs_f2 (m + m) K t ht (F 1) (hm 1 (by decide)) (hK 1 (by decide))
  obtain ⟨τ2, _, d2, e2⟩ := rs_f2 (m + m) K t ht (F 2) (hm 2 (by decide)) (hK 2 (by decide))
  have g0 := deg2_le d0 (LibAccEwParam.pow_le_exp ht (hd 0 (by decide)))
  have g1 := deg2_le d1 (LibAccEwParam.pow_le_exp ht (hd 1 (by decide)))
  have g2 := deg2_le d2 (LibAccEwParam.pow_le_exp ht (hd 2 (by decide)))
  generalize hDd : t ^ h' = D at g0 g1 g2 hD
  have hQ := deg2_add g0 (deg2_add (deg2_scale .w g1) (deg2_scale .w2 g2))
  obtain ⟨T, hTl, hTd, hTv⟩ := deg2_tm hQ
  let G : List Bool → Bool := fun y =>
    (!(xor (apAp 2 τ0 (F 0) y) (evA (asgB y) (F 0)))) && ((!(xor (apAp 2 τ1 (F 1) y) (evA (asgB y) (F 1)))) &&
      (!(xor (apAp 2 τ2 (F 2) y) (evA (asgB y) (F 2)))))
  have good : ∀ y, y.length = m + m → G y = true → tv4 y T = zv .w2 (LibAccAnfDeg3.full y.length) y := by
    intro y hy hg
    obtain ⟨h0, h1, h2⟩ := and3 hg
    rw [hTv y hy, xor_false h0, xor_false h1, xor_false h2, hF 0 (by decide) y hy, hF 1 (by decide) y hy, hF 2 (by decide) y hy,
      sel3 _ (md_lt (Nat.succ_pos 2) _), ← pw_md, zv_full]
  have hS := dist_of_ndB _ (ndB_filter G _ (ndB_cube (m + m)))
  have hl : ∀ x, x ∈ filterB G (cube (m + m)) → x.length = m + m := fun x hx =>
    allLen_mem (m + m) _ x (LibAccEwAvg.all_cube (m + m)) (mem_filterB G _ x hx).2
  have hc : m + m ≤ (m + 1) + (m + 1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (by lib_nat)))
  have hcnt := smol_count4 (m + m) (m + 1) D hc T hTl hTd _ hS hl (fun x hx => good x (hl x hx) (mem_filterB G _ x hx).1)
  have hbad : sumS (fun y => ib (!(G y))) (cube (m + m)) ≤
      errCntp 2 (m + m) (F 0) τ0 + (errCntp 2 (m + m) (F 1) τ1 + errCntp 2 (m + m) (F 2) τ2) := by
    refine Nat.le_trans (sumS_le_add _ (fun y => ib (xor (apAp 2 τ0 (F 0) y) (evA (asgB y) (F 0))))
      (fun y => ib (xor (apAp 2 τ1 (F 1) y) (evA (asgB y) (F 1))) + ib (xor (apAp 2 τ2 (F 2) y) (evA (asgB y) (F 2))))
      (fun y => bad3 _ _ _ _ _ _) _) (Nat.add_le_add_left ?_ _)
    exact sumS_le_add _ _ _ (fun _ => Nat.le_refl _) _
  have hlen := len_filterB G (cube (m + m))
  rw [LibAccEwAvg.len_cube] at hlen
  have h2 : 2 ^ (m + m) ≤ (errCntp 2 (m + m) (F 0) τ0 + (errCntp 2 (m + m) (F 1) τ1 + errCntp 2 (m + m) (F 2) τ2)) +
      nm (m + m) (m + 1 + (D + 1)) := by
    rw [← hlen]
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add hbad (Nat.le_trans hcnt (len_monos_le _ _)))
  have h1 : 2 ^ t * (errCntp 2 (m + m) (F 0) τ0 + (errCntp 2 (m + m) (F 1) τ1 + errCntp 2 (m + m) (F 2) τ2)) ≤
      2 ^ (m + m) * (3 * Sz) := by
    have a0 := Nat.le_trans e0 (Nat.mul_le_mul_left (2 ^ (m + m)) (hs 0 (by decide)))
    have a1 := Nat.le_trans e1 (Nat.mul_le_mul_left (2 ^ (m + m)) (hs 1 (by decide)))
    have a2 := Nat.le_trans e2 (Nat.mul_le_mul_left (2 ^ (m + m)) (hs 2 (by decide)))
    generalize errCntp 2 (m + m) (F 0) τ0 = x0 at a0
    generalize errCntp 2 (m + m) (F 1) τ1 = x1 at a1
    generalize errCntp 2 (m + m) (F 2) τ2 = x2 at a2
    generalize 2 ^ t = P at a0 a1 a2
    generalize 2 ^ (m + m) = N at a0 a1 a2
    have l : P * (x0 + (x1 + x2)) = P * x0 + (P * x1 + P * x2) := by lib_nat
    have r : N * (3 * Sz) = N * Sz + (N * Sz + N * Sz) := by lib_nat
    rw [l, r]
    exact Nat.add_le_add a0 (Nat.add_le_add a1 a2)
  exact lower_of_bound m (D + 1) (2 ^ t) (3 * Sz) _ h1 h2 hD

end LibAccMod3Lower2

#print axioms LibAccMod3Lower2.pw_succ4
#print axioms LibAccMod3Lower2.zv_full
#print axioms LibAccMod3Lower2.md3_lt
#print axioms LibAccMod3Lower2.pw_md
#print axioms LibAccMod3Lower2.sel3
#print axioms LibAccMod3Lower2.and3
#print axioms LibAccMod3Lower2.bad3
#print axioms LibAccMod3Lower2.deg2_scale
#print axioms LibAccMod3Lower2.mod3_lower2
