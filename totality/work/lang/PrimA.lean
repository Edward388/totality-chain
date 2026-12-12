/-
  lang/PrimA — T49 (general ℓ), cycle 830: **the ℓ-th power of the Gauss sum is primary**, G(χ)^ℓ ≡ −1 (mod (1 − ζ)²),
  in computational form. NthRecip writes G_χ^ℓ = A·(pζ⁰ − N) with A = (∏_{i ≤ k} J(χ^i, χ))·χ(ι(−1)), k = ℓ − 2,
  and the n-th power residue criterion reads χ(q⁻¹) = (A p)^m. Here, in a ring Q with π² = 0 and ℓ·1 = 0
  (think Q = ℤ[ζ_ℓ]/(1 − ζ)², π = ζ − 1), p − 1 = ℓ·2h, g a primitive root, u = (1 + π)^(dlog ·) (PrimJC.u):
    prim2      Σ_t u(t) w(1 − t) = −1 for two characters u, w of the PrimJ shape
    v_val, v_sum, v_sum_all, v_zero, v_one, v_lin   the powers u^c of u
    jac_c      J(u^(c+1), u) = −1          (every J(χ^i, χ) is primary)
    jpr_val    ∏_{i ≤ k} J(u^i, u) = (−1)^k
    iv_neg     ι(−1) = −1 in 𝔽_p
    u_neg      u(−1) = 1                   (g^(ℓh) = −1, dlog(−1) = ℓh, ℓ·1 = 0)
    pp_one     p·1 = 1 in Q
    gauss_prim A·p = −1 for k odd (k = ℓ − 2), i.e. G(χ)^ℓ ≡ −1 (mod (1 − ζ)²) — the general form of Quint18.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.PrimJC
import lang.GaussCritN
import lang.Euler
import lib.RingTac
import lib.Semi
import FiniteRecChain

namespace PrimA

open ZMod Frobenius YMChain GroupRing
open FiniteRecChain (ite_pos' ite_neg')

variable {Q : Type} (K : DetChain.CRing Q)

/-- **Σ_t u(t) w(1 − t) = −1** for two maps u, w with u(0) = w(0) = 0, u(1) = w(1) = 1, (u_t − 1)(w_s − 1) = 0, Σu = Σw = 0. -/
theorem prim2 (m : Nat) (u w : Zp m → Q) (hu0 : u (ring m).zero = K.zero) (hu1 : u (ring m).one = K.one)
    (_hw0 : w (ring m).zero = K.zero) (hw1 : w (ring m).one = K.one)
    (hsq : ∀ t s, t ≠ (ring m).zero → s ≠ (ring m).zero → K.mul (K.add (u t) (K.neg K.one)) (K.add (w s) (K.neg K.one)) = K.zero)
    (hsu : sumK K u (L m) = K.zero) (hsw : sumK K w (L m) = K.zero) (hp1 : nsm K m K.one = K.zero) :
    sumK K (fun t => K.mul (u t) (w ((ring m).add (ring m).one ((ring m).neg t)))) (L m) = K.neg K.one := by
  have pt : ∀ t, K.mul (u t) (w ((ring m).add (ring m).one ((ring m).neg t))) =
      K.add (K.add (u t) (w ((ring m).add (ring m).one ((ring m).neg t)))) (K.neg K.one) := fun t => by
    have hz : K.mul (K.add (u t) (K.neg K.one)) (K.add (w ((ring m).add (ring m).one ((ring m).neg t))) (K.neg K.one)) = K.zero := by
      by_cases ht : t = (ring m).zero
      · rw [ht, hu0, show (ring m).add (ring m).one ((ring m).neg (ring m).zero) = (ring m).one by lib_ring, hw1]
        lib_ring
      · by_cases ht1 : t = (ring m).one
        · rw [ht1, hu1]; lib_ring
        · apply hsq t _ ht
          intro h
          apply ht1
          calc t = (ring m).add (ring m).zero t := by lib_ring
            _ = (ring m).add ((ring m).add (ring m).one ((ring m).neg t)) t := by rw [h]
            _ = (ring m).one := by lib_ring
    calc K.mul (u t) (w ((ring m).add (ring m).one ((ring m).neg t)))
        = K.add (K.add (K.add (u t) (w ((ring m).add (ring m).one ((ring m).neg t)))) (K.neg K.one))
            (K.mul (K.add (u t) (K.neg K.one)) (K.add (w ((ring m).add (ring m).one ((ring m).neg t))) (K.neg K.one))) := by lib_ring
      _ = _ := by rw [hz]; lib_ring
  rw [sumK_ext K _ _ pt, sumK_add, sumK_add, hsu, flip K m w (ring m).one, hsw, Stick1.sumK_negK K (fun _ => K.one)]
  show K.add (K.add K.zero K.zero) (K.neg (sumK K (fun _ : Zp m => K.one) (CMInert.allZ m (m + 1)))) = K.neg K.one
  rw [TeichChar.sum_one_allZ K m (m + 1)]
  show K.add (K.add K.zero K.zero) (K.neg (K.add (nsm K m K.one) K.one)) = K.neg K.one
  rw [hp1]
  lib_ring

theorem pw_one : ∀ c : Nat, pw K K.one c = K.one
  | 0 => rfl
  | c + 1 => by show K.mul (pw K K.one c) K.one = K.one; rw [pw_one c]; lib_ring

variable (π : Q) (hπ : K.mul π π = K.zero) (j : Nat) (g : Zp (j + 1 + 1))

/-- v_c = u^c = (1 + π)^(c·dlog ·). -/
def v (c : Nat) (a : Zp (j + 1 + 1)) : Q := pw K (PrimJC.u K π (j + 1) g a) c

include hπ in
theorem sq0_lin (c : Nat) (a : Q) :
    pw K (K.add K.one (K.mul a π)) c = K.add K.one (K.mul (K.mul (nsm K c K.one) a) π) := by
  have hx : K.mul (K.mul a π) (K.mul a π) = K.zero := by
    calc K.mul (K.mul a π) (K.mul a π) = K.mul (K.mul a a) (K.mul π π) := by lib_ring
      _ = K.zero := by rw [hπ]; lib_ring
  rw [Teich.sq0_pow K (K.mul a π) hx c, Teich.nsm_one_mul K c (K.mul a π)]
  lib_ring

include hπ in
/-- u(t) = 1 + dlog(t)·π and u^c(t) = 1 + c·dlog(t)·π for t ≠ 0. -/
theorem v_lin (c : Nat) (t : Zp (j + 1 + 1)) (ht : t ≠ (ring (j + 1 + 1)).zero) :
    v K π j g c t = K.add K.one (K.mul (K.mul (nsm K c K.one) (nsm K (DLogF.dlog (j + 1) g t) K.one)) π) := by
  unfold v PrimJC.u
  rw [ite_neg' _ _ ht, PrimJC.u_pow K π hπ, sq0_lin K π hπ]

include hπ in
theorem u_lin (t : Zp (j + 1 + 1)) (ht : t ≠ (ring (j + 1 + 1)).zero) :
    PrimJC.u K π (j + 1) g t = K.add K.one (K.mul (nsm K (DLogF.dlog (j + 1) g t) K.one) π) := by
  unfold PrimJC.u
  rw [ite_neg' _ _ ht, PrimJC.u_pow K π hπ]

theorem u_zero : PrimJC.u K π (j + 1) g (ring (j + 1 + 1)).zero = K.zero := by
  unfold PrimJC.u; rw [ite_pos' _ _ rfl]

theorem v_zero (c : Nat) : v K π j g (c + 1) (ring (j + 1 + 1)).zero = K.zero := by
  unfold v; rw [u_zero K π j g]; exact HasseCM.pw_zero_succ K c

theorem u_one (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) :
    PrimJC.u K π (j + 1) g (ring (j + 1 + 1)).one = K.one := by
  have e : DLogF.dlog (j + 1) g (ring (j + 1 + 1)).one = 0 :=
    DLogF.dlog_pw (j + 1) hpr g hg (PrimJC.g_ne_zero (j + 1) g hg) 0 (Nat.zero_lt_succ (j + 1))
  unfold PrimJC.u; rw [ite_neg' _ _ (PowerSum.one_ne_zero' (j + 1)), e]; try rfl

theorem v_one (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (c : Nat) :
    v K π j g c (ring (j + 1 + 1)).one = K.one := by
  unfold v; rw [u_one K π j g hpr hg]; exact pw_one K c

include hπ in
theorem v_val (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (c k : Nat) (hk : k < j + 1 + 1) :
    v K π j g c (pw (ring (j + 1 + 1)) g k) = K.add K.one (K.mul (K.mul (nsm K c K.one) (nsm K k K.one)) π) := by
  rw [v_lin K π hπ j g c _ (DLog.pw_ne_zero (j + 1) hpr g (PrimJC.g_ne_zero (j + 1) g hg) k),
    DLogF.dlog_pw (j + 1) hpr g hg (PrimJC.g_ne_zero (j + 1) g hg) k hk]

include hπ in
theorem v_sum (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (c : Nat) :
    ∀ k, k ≤ j + 1 + 1 → sumK K (v K π j g c) (DLog.pows (j + 1) g k) =
      K.add (nsm K k K.one) (K.mul (K.mul (nsm K c K.one) (nsm K (PrimJC.tri k) K.one)) π)
  | 0, _ => by show K.zero = K.add K.zero (K.mul (K.mul (nsm K c K.one) K.zero) π); lib_ring
  | k + 1, hk => by
    show K.add (v K π j g c (pw (ring (j + 1 + 1)) g k)) (sumK K (v K π j g c) (DLog.pows (j + 1) g k)) =
      K.add (K.add (nsm K k K.one) K.one) (K.mul (K.mul (nsm K c K.one) (nsm K (PrimJC.tri k + k) K.one)) π)
    rw [v_val K π hπ j g hpr hg c k hk, v_sum hpr hg c k (Nat.le_of_succ_le hk), nsm_add]
    lib_ring

include hπ in
/-- **Σ_a u^(c+1)(a) = 0** when ℓ·1 = 0 and p − 1 = ℓ·2h. -/
theorem v_sum_all (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (l h : Nat) (hl : nsm K l K.one = K.zero)
    (hN : j + 1 + 1 = l * (2 * h)) (c : Nat) :
    sumK K (v K π j g (c + 1)) (L (j + 1 + 1)) = K.zero := by
  show sumK K (v K π j g (c + 1)) (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) = K.zero
  rw [DLog.sum_split (j + 1) K hpr g hg, v_sum K π hπ j g hpr hg (c + 1) (j + 1 + 1) (Nat.le_refl _),
    PrimJC.tri_val l h (j + 1) hN, v_zero K π j g c, hN, nsm_mul_nat K l K.one (2 * h), nsm_mul_nat K l K.one (h * (j + 1)), hl,
    Teich.nsm_zero, Teich.nsm_zero]
  lib_ring

theorem hp1 (l h : Nat) (hl : nsm K l K.one = K.zero) (hN : j + 1 + 1 = l * (2 * h)) :
    nsm K (j + 1 + 1) K.one = K.zero := by
  rw [hN, nsm_mul_nat K l K.one (2 * h), hl, Teich.nsm_zero]

include hπ in
/-- **J(χ^(c+1), χ) ≡ −1 (mod (1 − ζ)²)**. -/
theorem jac_c (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (l h : Nat) (hl : nsm K l K.one = K.zero)
    (hN : j + 1 + 1 = l * (2 * h)) (c : Nat) :
    CharSumGen.J2 K j (CharSumGen.psp K j (PrimJC.u K π (j + 1) g) (c + 1)) (PrimJC.u K π (j + 1) g) = K.neg K.one := by
  show sumK K (fun t => K.mul (v K π j g (c + 1) t)
      (PrimJC.u K π (j + 1) g ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))) (L (j + 1 + 1)) = K.neg K.one
  apply prim2 K (j + 1 + 1) (v K π j g (c + 1)) (PrimJC.u K π (j + 1) g)
  · exact v_zero K π j g c
  · exact v_one K π j g hpr hg (c + 1)
  · exact u_zero K π j g
  · exact u_one K π j g hpr hg
  · intro t s ht hs
    rw [v_lin K π hπ j g (c + 1) t ht, u_lin K π hπ j g s hs]
    calc K.mul (K.add (K.add K.one (K.mul (K.mul (nsm K (c + 1) K.one) (nsm K (DLogF.dlog (j + 1) g t) K.one)) π)) (K.neg K.one))
          (K.add (K.add K.one (K.mul (nsm K (DLogF.dlog (j + 1) g s) K.one) π)) (K.neg K.one))
        = K.mul (K.mul (K.mul (nsm K (c + 1) K.one) (nsm K (DLogF.dlog (j + 1) g t) K.one)) (nsm K (DLogF.dlog (j + 1) g s) K.one))
            (K.mul π π) := by lib_ring
      _ = K.zero := by rw [hπ]; lib_ring
  · exact v_sum_all K π hπ j g hpr hg l h hl hN c
  · exact PrimJC.sum_u K π hπ (j + 1) g hpr hg l h hl hN
  · exact hp1 K j l h hl hN

include hπ in
/-- **∏_{i ≤ k} J(χ^i, χ) ≡ (−1)^k (mod (1 − ζ)²)**. -/
theorem jpr_val (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (l h : Nat) (hl : nsm K l K.one = K.zero)
    (hN : j + 1 + 1 = l * (2 * h)) :
    ∀ k, CharSumGen.jpr K j (PrimJC.u K π (j + 1) g) k = pw K (K.neg K.one) k
  | 0 => rfl
  | k + 1 => by
    show K.mul (CharSumGen.jpr K j (PrimJC.u K π (j + 1) g) k)
        (CharSumGen.J2 K j (CharSumGen.psp K j (PrimJC.u K π (j + 1) g) (k + 1)) (PrimJC.u K π (j + 1) g)) =
      K.mul (pw K (K.neg K.one) k) (K.neg K.one)
    rw [jpr_val hpr hg l h hl hN k, jac_c K π hπ j g hpr hg l h hl hN k]

theorem neg_one_ne : (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero := fun h => by
  apply PowerSum.one_ne_zero' (j + 1)
  calc (ring (j + 1 + 1)).one = (ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) := by lib_ring
    _ = (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).zero := by rw [h]
    _ = (ring (j + 1 + 1)).zero := by lib_ring

/-- **ι(−1) = −1** in 𝔽_p. -/
theorem iv_neg (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) :
    CharSumGen.iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one := by
  have e := CharSumGen.iv_mul j hpr _ (neg_one_ne j)
  calc CharSumGen.iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)
      = (ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).mul (CharSumGen.iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
          ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) := by lib_ring
    _ = (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one := by rw [e]

theorem lt_double : ∀ M : Nat, 0 < M → M < M + M
  | 0, h0 => absurd h0 (Nat.lt_irrefl 0)
  | M + 1, _ => Nat.lt_of_succ_le (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le M)) (M + 1))

theorem not_dvd_small (N M : Nat) (h0 : 0 < M) (hM : M < N) (hd : N ∣ M) : False := by
  obtain ⟨c, hc⟩ := hd
  cases c with
  | zero => rw [hc] at h0; exact Nat.lt_irrefl 0 h0
  | succ c =>
    have : N ≤ M := by
      rw [hc]
      exact Nat.le_trans (Nat.le_add_left N (N * c)) (Nat.le_of_eq (show N * c + N = N * (c + 1) from rfl))
    exact Nat.lt_irrefl M (Nat.lt_of_lt_of_le hM this)

include hπ in
/-- **χ(−1) ≡ 1**: g^(ℓh) = −1, so dlog(−1) = ℓh and (1 + π)^(ℓh) = 1 when ℓ·1 = 0. -/
theorem u_neg (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (l h : Nat) (hl : nsm K l K.one = K.zero)
    (hN : j + 1 + 1 = l * (2 * h)) :
    PrimJC.u K π (j + 1) g ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) = K.one := by
  have hM : j + 1 + 1 = l * h + l * h := hN.trans (by lib_nat)
  have hpos : 0 < l * h := by
    cases e : l * h with
    | zero => rw [e] at hM; exact Nat.noConfusion hM
    | succ M => exact Nat.zero_lt_succ M
  have hlt : l * h < j + 1 + 1 := by rw [hM]; exact lt_double (l * h) hpos
  have hsq : (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) g (l * h)) (pw (ring (j + 1 + 1)) g (l * h)) = (ring (j + 1 + 1)).one := by
    rw [← HasseCM.pw_add', ← hM]; exact hg.1
  have hy : pw (ring (j + 1 + 1)) g (l * h) = (ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one := by
    cases Euler.sq_one (ring (j + 1 + 1)) (ZMod.nozd (j + 1) hpr) _ hsq with
    | inl h1 => exact absurd (hg.2 (l * h) h1) (fun hd => not_dvd_small (j + 1 + 1) (l * h) hpos hlt hd)
    | inr h1 => exact h1
  rw [u_lin K π hπ j g _ (neg_one_ne j), ← hy, DLogF.dlog_pw (j + 1) hpr g hg (PrimJC.g_ne_zero (j + 1) g hg) (l * h) hlt,
    nsm_mul_nat K l K.one h, hl, Teich.nsm_zero]
  lib_ring

/-- p·1 = 1 in Q. -/
theorem pp_one (l h : Nat) (hl : nsm K l K.one = K.zero) (hN : j + 1 + 1 = l * (2 * h)) : CharSumGen.Pp K j = K.one := by
  show sumK K (fun _ : Zp (j + 1 + 1) => K.one) (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) = K.one
  rw [TeichChar.sum_one_allZ K (j + 1 + 1) (j + 1 + 1 + 1)]
  show K.add (nsm K (j + 1 + 1) K.one) K.one = K.one
  rw [hp1 K j l h hl hN]
  lib_ring

theorem pw_neg_odd : ∀ r : Nat, pw K (K.neg K.one) (2 * r + 1) = K.neg K.one
  | 0 => by show K.mul K.one (K.neg K.one) = K.neg K.one; lib_ring
  | r + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) (2 * r + 1)) (K.neg K.one)) (K.neg K.one) = K.neg K.one
    rw [pw_neg_odd r]; lib_ring

include hπ in
/-- **A·p ≡ −1 (mod (1 − ζ)²)**, A = (∏_{i ≤ k} J(χ^i, χ))·χ(ι(−1)), k odd (k = ℓ − 2): the coefficient of
    G(χ)^ℓ = A·(pζ⁰ − N) (CharSumGen.gpow_n) and the base of the criterion χ(q⁻¹) = (A p)^m (NthRecip) is primary. -/
theorem gauss_prim (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (l h : Nat) (hl : nsm K l K.one = K.zero)
    (hN : j + 1 + 1 = l * (2 * h)) (r : Nat) :
    K.mul (K.mul (CharSumGen.jpr K j (PrimJC.u K π (j + 1) g) (2 * r + 1))
        (PrimJC.u K π (j + 1) g (CharSumGen.iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))
      (CharSumGen.Pp K j) = K.neg K.one := by
  rw [jpr_val K π hπ j g hpr hg l h hl hN, pw_neg_odd K r, iv_neg j hpr, u_neg K π hπ j g hpr hg l h hl hN,
    pp_one K j l h hl hN]
  lib_ring

end PrimA

#print axioms PrimA.prim2
#print axioms PrimA.pw_one
#print axioms PrimA.sq0_lin
#print axioms PrimA.v_lin
#print axioms PrimA.u_lin
#print axioms PrimA.u_zero
#print axioms PrimA.v_zero
#print axioms PrimA.u_one
#print axioms PrimA.v_one
#print axioms PrimA.v_val
#print axioms PrimA.v_sum
#print axioms PrimA.v_sum_all
#print axioms PrimA.hp1
#print axioms PrimA.jac_c
#print axioms PrimA.jpr_val
#print axioms PrimA.neg_one_ne
#print axioms PrimA.iv_neg
#print axioms PrimA.lt_double
#print axioms PrimA.not_dvd_small
#print axioms PrimA.u_neg
#print axioms PrimA.pp_one
#print axioms PrimA.pw_neg_odd
#print axioms PrimA.gauss_prim
