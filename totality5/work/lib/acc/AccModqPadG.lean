/-
  lib/acc/AccModqPadG.lean — T46 shared library, P vs NP cell 5' (round 279, W37 tool (d) for every odd prime p and
  every q). Designed to avoid W39/W40 (works for all formulas, no symmetrization). General padding: a formula G that
  decides [|z| ≡ 0 (mod q)] on q + 2m bits, with the first q inputs fixed to c_r ones and d_r zeros
  (c_r + d_r = q, c_r + r ≡ 0 mod q), decides [|y| ≡ r (mod q)] on the remaining 2m bits (beq_mdq, ev_padG); so
  modq_padG: if ω is a primitive-q-th-root-style element modulo p (the hypotheses of AccModqLower.modq_lower) then a
  single MOD p formula for MOD_q has size ≥ p^t / (4q) − lvA G − 1.
    rep, len_rep, cnt_rep_t, cnt_rep_f, beq_mdq, beq_ge, padR, ev_padG, modq_padG
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModqPad

namespace LibAccModqPadG
open Found.Pnp815 LibMod LibAccF3Deg LibAccFpDeg LibAccFpAp LibAccEwAF2 LibAccEwAF3 LibAccModqTarget LibAccModqLower
open LibAccCompose LibAccEwDegOps LibAccModqPad

def rep (b : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => b :: rep b n

theorem len_rep (b : Bool) : ∀ n, (rep b n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_rep b n)

theorem cnt_rep_t : ∀ n, cntB (rep true n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (cnt_rep_t n)

theorem cnt_rep_f : ∀ n, cntB (rep false n) = 0
  | 0 => rfl
  | n + 1 => cnt_rep_f n

/-- **Residue shift: [c + N ≡ 0 (mod k+1)] = [N ≡ r] when c + r ≡ 0 and r < k + 1.** -/
theorem beq_mdq (k c r N : Nat) (hr : r < k + 1) (hc : md (k + 1) (c + r) = 0) :
    Nat.beq (md (k + 1) (c + N)) 0 = Nat.beq (md (k + 1) N) r := by
  have hq : 0 < k + 1 := Nat.succ_pos k
  rw [← md_add_r hq c N]
  have ht := md_lt hq N
  generalize md (k + 1) N = t at ht ⊢
  have back : ∀ s, md (k + 1) (c + s) = 0 → md (k + 1) s = md (k + 1) (k * c) := fun s hs => by
    rw [← md_add_mul hq s c, show s + (k + 1) * c = (c + s) + k * c by lib_nat, ← md_add_l hq (c + s) (k * c), hs,
      Nat.zero_add]
  match h : Nat.beq t r with
  | true =>
    have e : t = r := beq_true h
    rw [e, hc]; rfl
  | false =>
    match h2 : Nat.beq (md (k + 1) (c + t)) 0 with
    | false => rfl
    | true =>
      have z := beq_true h2
      have e : t = r := by
        have a1 := back t z
        have a2 := back r hc
        rw [md_of_lt hq ht] at a1
        rw [md_of_lt hq hr] at a2
        exact a1.trans a2.symm
      rw [e, beq_self r] at h
      exact Bool.noConfusion h

theorem beq_ge (q N r : Nat) (hq : 0 < q) (hr : q ≤ r) : Nat.beq (md q N) r = false := by
  have ht := md_lt hq N
  generalize md q N = t at ht ⊢
  match h : Nat.beq t r with
  | false => rfl
  | true =>
    have e : t = r := beq_true h
    rw [e] at ht
    exact absurd (Nat.lt_of_lt_of_le ht hr) (Nat.lt_irrefl r)

/-- residue formulas from one formula G, paddings pc r ones and pd r zeros. -/
def padR (q : Nat) (pc pd : Nat → Nat) (G : AF) (r : Nat) : AF :=
  cond (Nat.blt r q) (substA (sP (rep true (pc r) ++ rep false (pd r))) G) (.orG .nil)

theorem ev_padG (k m : Nat) (pc pd : Nat → Nat) (G : AF)
    (hG : ∀ z : List Bool, z.length = (k + 1) + (m + m) → evA (asgB z) G = Nat.beq (md (k + 1) (cntB z)) 0)
    (hpl : ∀ r, r < k + 1 → pc r + pd r = k + 1) (hpc : ∀ r, r < k + 1 → md (k + 1) (pc r + r) = 0)
    (r : Nat) (y : List Bool) (hy : y.length = m + m) :
    evA (asgB y) (padR (k + 1) pc pd G r) = Nat.beq (md (k + 1) (cntB y)) r := by
  unfold padR
  match hb : Nat.blt r (k + 1) with
  | true =>
    have hr : r < k + 1 := Nat.le_of_ble_eq_true hb
    show evA (asgB y) (substA (sP (rep true (pc r) ++ rep false (pd r))) G) = _
    rw [ev_sub, ev_congr _ _ (ev_sP y _) G,
      hG _ (by rw [len_app, len_app, len_rep, len_rep, hpl r hr, hy]), cnt_app, cnt_app, cnt_rep_t, cnt_rep_f,
      Nat.add_zero]
    exact beq_mdq k (pc r) r _ hr (hpc r hr)
  | false =>
    have hr : k + 1 ≤ r := match Nat.decLt r (k + 1) with
      | isTrue h => Bool.noConfusion (hb.symm.trans (Nat.ble_eq_true_of_le h))
      | isFalse h => Nat.le_of_not_lt h
    exact (beq_ge (k + 1) _ r (Nat.succ_pos k) hr).symm

/-- **Smolensky for one MOD_q formula: size ≥ p^t / (4q) − lvA − 1.** -/
theorem modq_padG (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ω ω' u : Int) (j : Nat) (hwq : CongM (2 * hO - 1) (pw ω (j + 1)) 1) (hw : CongM (2 * hO - 1) (ω * ω') 1)
    (hu : CongM (2 * hO - 1) ((ω - 1) * u) 1)
    (pc pd : Nat → Nat) (hpl : ∀ r, r < j + 1 → pc r + pd r = j + 1) (hpc : ∀ r, r < j + 1 → md (j + 1) (pc r + r) = 0)
    (m K t h' Sz Lv : Nat) (ht : 1 ≤ t) (G : AF)
    (hm : ModPp (k + 1) G) (hK : FanK K G) (hd : dpA G ≤ h') (hs : szA G ≤ Sz) (hl : lvA G ≤ Lv)
    (hG : ∀ z : List Bool, z.length = (j + 1) + (m + m) → evA (asgB z) G = Nat.beq (md (j + 1) (cntB z)) 0)
    (hD : 16 * (((t * k) ^ (h' + 1) + 1 + 1) * ((t * k) ^ (h' + 1) + 1 + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * ((j + 1) * (Sz + Lv + 1)) := by
  refine modq_lower k hk hq hO hh ω ω' u (j + 1) (Nat.succ_pos j) hwq hw hu m K t (h' + 1) (Sz + Lv + 1) ht
    (padR (j + 1) pc pd G) ?_ ?_ ?_ ?_ (fun r y hy => ev_padG j m pc pd G hG hpl hpc r y hy) hD
  · intro r; unfold padR
    cases Nat.blt r (j + 1)
    · exact True.intro
    · exact modp_sub _ (k + 1) (sP_mod (k + 1) _) G hm
  · intro r; unfold padR
    cases Nat.blt r (j + 1)
    · exact ⟨Nat.zero_le K, True.intro⟩
    · exact fan_sub _ K (sP_fan K _) G hK
  · intro r; unfold padR
    cases Nat.blt r (j + 1)
    · exact Nat.succ_le_succ (Nat.zero_le h')
    · exact Nat.le_trans (dp_sub _ 1 (sP_dp _) G) (Nat.add_le_add_right hd 1)
  · intro r; unfold padR
    cases Nat.blt r (j + 1)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.le_trans (sz_sub _ 1 (sP_sz _) G)
        (Nat.le_trans (Nat.add_le_add hs (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) hl)) (Nat.le_succ _))

end LibAccModqPadG

#print axioms LibAccModqPadG.len_rep
#print axioms LibAccModqPadG.cnt_rep_t
#print axioms LibAccModqPadG.cnt_rep_f
#print axioms LibAccModqPadG.beq_mdq
#print axioms LibAccModqPadG.beq_ge
#print axioms LibAccModqPadG.ev_padG
#print axioms LibAccModqPadG.modq_padG
