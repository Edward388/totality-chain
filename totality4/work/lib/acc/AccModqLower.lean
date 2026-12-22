/-
  lib/acc/AccModqLower.lean — T46 shared library, P vs NP cell 5' (round 271, wall W37 attack (a)): **Smolensky's lower
  bound for MOD_q residues modulo an odd prime p** (q ≠ p allowed; needs ω with ω^q ≡ 1, ω·ω' ≡ 1, (ω − 1)u ≡ 1 mod p,
  e.g. q | p − 1). If AF formulas F 0, …, F (q−1) with only MOD p gates, fan-in ≤ K, depth ≤ h' and size ≤ Sz compute
  the residue indicators [|y| ≡ r (mod q)] on 2m bits, then p^t ≤ 4·q·Sz whenever 16(((p−1)t)^h' + 2)² ≤ 3m + 1
  (modq_lower). The q approximations of AccFpRS.rs_fp are combined with weights ω^r (combR) into a function of degree
  ((p−1)t)^h' that equals Σ_r ω^r·[|y| ≡ r] ≡ ω^{|y|} (AccModqTarget.wL_sel) off the union of the error sets, and
  AccSmolCountW.smol_countW bounds the rest.
    sum_ib_true, ib_and, combR, modq_bound, modq_lower
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSmolCountW
import lib.acc.AccModqTarget
import lib.acc.AccFpLower
import lib.acc.AccUnionL

namespace LibAccModqLower
open Found.Pnp815 LibMod LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYCoef LibAccSmolCount LibAccF3Deg LibAccF3Par
  LibAccEwAF2 LibAccEwAF3 LibAccSmallBias LibAccRSCount LibAccFpDeg LibAccFpGates LibAccFpAp LibAccFpRS LibAccSplitW
  LibAccSmolCountW LibAccModqTarget LibAccFpLower LibAccEwSplit

theorem sum_ib_true : ∀ l : List (List Bool), sumS (fun _ => ib (!true)) l = 0
  | [] => rfl
  | _ :: l => by show 0 + sumS (fun _ => ib (!true)) l = 0; rw [sum_ib_true l]

theorem ib_and (a b : Bool) : ib (!(a && b)) ≤ ib (!a) + ib (!b) := by
  cases a <;> cases b <;> decide

/-- **combining the approximations of the first R residue formulas.** -/
theorem combR (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ω : Int) (q ell K t h' Sz : Nat) (ht : 1 ≤ t) (F : Nat → AF)
    (hm : ∀ r, ModPp (k + 1) (F r)) (hK : ∀ r, FanK K (F r)) (hd : ∀ r, dpA (F r) ≤ h') (hs : ∀ r, szA (F r) ≤ Sz)
    (hF : ∀ r y, y.length = ell → evA (asgB y) (F r) = Nat.beq (md q (cntB y)) r) :
    ∀ R, ∃ (G : List Bool → Bool) (Qf : List Bool → Int) (E : Nat),
      DegTp (2 * hO - 1) ell ((t * k) ^ h') Qf ∧ (k + 1) ^ t * E ≤ R * (2 ^ ell * Sz) ∧
      sumS (fun y => ib (!(G y))) (cube ell) ≤ E ∧
      ∀ y, y.length = ell → G y = true → Qf y = selR ω (md q (cntB y)) R
  | 0 => ⟨fun _ => true, fun _ => 0, 0, degTp_eqd (Nat.zero_add _) (degTp_mono (degTp_const _ ell 0) _),
      Nat.le_trans (Nat.le_of_eq (Nat.mul_zero _)) (Nat.zero_le _), Nat.le_of_eq (sum_ib_true (cube ell)),
      fun _ _ _ => rfl⟩
  | R + 1 => by
    obtain ⟨G, Qf, E, dQ, hE, hG, hQ⟩ := combR k hk hq hO hh ω q ell K t h' Sz ht F hm hK hd hs hF R
    obtain ⟨τ, _, hdeg, herr⟩ := rs_fp k hk hq hO hh ell K t ht (F R) (hm R) (hK R)
    rw [hh] at hdeg
    have htk : 1 ≤ t * k := Nat.mul_le_mul ht hk
    obtain ⟨n, en⟩ := Nat.le.dest (LibAccEwParam.pow_le_exp htk (hd R))
    have d2 : DegTp (2 * hO - 1) ell ((t * k) ^ h') (fun y => pw ω R * i3 (apAp (k + 1) τ (F R) y)) :=
      degTp_eqd (Nat.zero_add _) (degTp_mul (degTp_const _ ell (pw ω R)) (degTp_eqd en (degTp_mono hdeg n)))
    refine ⟨fun y => G y && !(xor (apAp (k + 1) τ (F R) y) (evA (asgB y) (F R))),
      fun y => Qf y + pw ω R * i3 (apAp (k + 1) τ (F R) y), E + errCntp (k + 1) ell (F R) τ,
      degTp_add dQ d2, ?_, ?_, ?_⟩
    · have e1 : (k + 1) ^ t * (E + errCntp (k + 1) ell (F R) τ) =
          (k + 1) ^ t * E + (k + 1) ^ t * errCntp (k + 1) ell (F R) τ := by
        generalize (k + 1) ^ t = P; generalize errCntp (k + 1) ell (F R) τ = X; lib_nat
      rw [e1]
      refine Nat.le_trans (Nat.add_le_add hE (Nat.le_trans herr (Nat.mul_le_mul_left _ (hs R)))) (Nat.le_of_eq ?_)
      generalize 2 ^ ell * Sz = Z; lib_nat
    · refine Nat.le_trans (LibAccUnionL.sumS_le_add _ (fun y => ib (!(G y)))
        (fun y => ib (xor (apAp (k + 1) τ (F R) y) (evA (asgB y) (F R)))) (fun y => ?_) _) (Nat.add_le_add_right hG _)
      refine Nat.le_trans (ib_and _ _) (Nat.add_le_add_left (Nat.le_of_eq ?_) _)
      cases xor (apAp (k + 1) τ (F R) y) (evA (asgB y) (F R)) <;> rfl
    · intro y hy hg
      have hg' : (G y && !(xor (apAp (k + 1) τ (F R) y) (evA (asgB y) (F R)))) = true := hg
      cases e1 : G y with
      | false => rw [e1] at hg'; exact Bool.noConfusion hg'
      | true =>
        rw [e1] at hg'
        have hx : apAp (k + 1) τ (F R) y = evA (asgB y) (F R) := xor_false hg'
        show Qf y + pw ω R * i3 (apAp (k + 1) τ (F R) y) = selR ω (md q (cntB y)) R + pw ω R * i3 (Nat.beq (md q (cntB y)) R)
        rw [hQ y hy e1, hx, hF R y hy]

/-- **the Smolensky inequality for MOD_q residues modulo an odd prime.** -/
theorem modq_bound (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ω ω' u : Int) (q : Nat) (hq0 : 0 < q) (hwq : CongM (2 * hO - 1) (pw ω q) 1) (hw : CongM (2 * hO - 1) (ω * ω') 1)
    (hu : CongM (2 * hO - 1) ((ω - 1) * u) 1)
    (ell K t h' Sz c : Nat) (ht : 1 ≤ t) (hc : ell + 1 ≤ c + c) (F : Nat → AF)
    (hm : ∀ r, ModPp (k + 1) (F r)) (hK : ∀ r, FanK K (F r)) (hd : ∀ r, dpA (F r) ≤ h') (hs : ∀ r, szA (F r) ≤ Sz)
    (hF : ∀ r y, y.length = ell → evA (asgB y) (F r) = Nat.beq (md q (cntB y)) r) :
    ∃ E, (k + 1) ^ t * E ≤ 2 ^ ell * (q * Sz) ∧ 2 ^ ell ≤ E + nm ell (c + ((t * k) ^ h' + 1)) := by
  obtain ⟨G, Qf, E, dQ, hE, hG, hQ⟩ := combR k hk hq hO hh ω q ell K t h' Sz ht F hm hK hd hs hF q
  refine ⟨E, Nat.le_trans hE (Nat.le_of_eq (by generalize 2 ^ ell = N; lib_nat)), ?_⟩
  generalize hD : (t * k) ^ h' = D at dQ
  have hS := ndB_filter G _ (ndB_cube ell)
  have hl : ∀ x, x ∈ filterB G (cube ell) → x.length = ell := fun x hx =>
    allLen_mem ell _ x (LibAccEwAvg.all_cube ell) (mem_filterB G _ x hx).2
  have hcg : ∀ x, x ∈ filterB G (cube ell) → CongM (2 * hO - 1) (Qf x) (wL ω x) := fun x hx => by
    rw [hQ x (hl x hx) (mem_filterB G _ x hx).1]
    exact cm_symm (wL_sel hq0 hwq x)
  have hcnt := smol_countW k hk hO hh ω ω' u hw hu ell c c D (c + D) hc (Nat.le_trans (Nat.le_add_right c D) (Nat.le_succ _))
    (Nat.le_trans (Nat.le_of_eq (by lib_nat : D + c = c + D)) (Nat.le_succ _)) Qf dQ _ hS hl hcg
  have hlen := len_filterB G (cube ell)
  rw [LibAccEwAvg.len_cube] at hlen
  rw [← hlen]
  refine Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add hG (Nat.le_trans hcnt (Nat.le_of_eq ?_)))
  show nm ell (c + D + 1) = nm ell (c + (D + 1))
  rfl

/-- **Smolensky: the MOD_q residues need size ≥ p^t / (4q) for formulas with MOD p gates.** -/
theorem modq_lower (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ω ω' u : Int) (q : Nat) (hq0 : 0 < q) (hwq : CongM (2 * hO - 1) (pw ω q) 1) (hw : CongM (2 * hO - 1) (ω * ω') 1)
    (hu : CongM (2 * hO - 1) ((ω - 1) * u) 1)
    (m K t h' Sz : Nat) (ht : 1 ≤ t) (F : Nat → AF)
    (hm : ∀ r, ModPp (k + 1) (F r)) (hK : ∀ r, FanK K (F r)) (hd : ∀ r, dpA (F r) ≤ h') (hs : ∀ r, szA (F r) ≤ Sz)
    (hF : ∀ r y, y.length = m + m → evA (asgB y) (F r) = Nat.beq (md q (cntB y)) r)
    (hD : 16 * (((t * k) ^ h' + 1 + 1) * ((t * k) ^ h' + 1 + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * (q * Sz) := by
  have hc : m + m + 1 ≤ (m + 1) + (m + 1) := Nat.le_of_lt (by
    show m + m + 1 < m + 1 + (m + 1)
    have e : m + 1 + (m + 1) = m + m + 1 + 1 := by lib_nat
    rw [e]; exact Nat.lt_succ_self _)
  obtain ⟨E, h1, h2⟩ := modq_bound k hk hq hO hh ω ω' u q hq0 hwq hw hu (m + m) K t h' Sz (m + 1) ht hc F hm hK hd hs hF
  exact lower_of_bound m _ _ _ E h1 h2 hD

end LibAccModqLower

#print axioms LibAccModqLower.sum_ib_true
#print axioms LibAccModqLower.ib_and
#print axioms LibAccModqLower.combR
#print axioms LibAccModqLower.modq_bound
#print axioms LibAccModqLower.modq_lower
