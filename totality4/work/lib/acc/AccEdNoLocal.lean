/-
  lib/acc/AccEdNoLocal.lean — T46 shared library, P vs NP cell 5' (round 46, wall W5 for the source language): no
  local oracle formula for element distinctness. If an AND of oracle gates, each over at most ℓ variables, computes
  ED_K on K + 1 blocks of w + u bits (any oracle), then
      w·K·(K + 1) ≤ ℓ·(ℓ·t) + (K + 1)        (ed_no_local, t = number of oracle gates)
  so with t ≈ m^{1+o(1)} gates (m = (K+1)(w+u) input bits) the fan-in must be ℓ ≥ m^{1/2−o(1)}: element distinctness,
  and through the projection chain of AccSig3Bin the language Sig3Lang, is not locally magnifiable at fan-in m^{o(1)}.
  Pieces: AccNechED (2^{wK} separated subfunctions per block), AccW5Sum.w5_total.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Sum

namespace LibAccEdNoLocal
open Found.Pnp815 LibAccNechAF LibAccNechSep LibAccNechCount LibAccNechED LibAccMagLocal LibAccMagNechOracle LibAccW5Sum

theorem pow_lt2 : ∀ a : Nat, a < 2 ^ a
  | 0 => Nat.lt_succ_self 0
  | a + 1 => by
    show a + 1 < 2 ^ a * 2
    rw [Nat.mul_two]
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ (pow_lt2 a)) (Nat.add_le_add_left (LibAccClosedArith.one_le_pow (Nat.le_succ 1) a) _)

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    rw [← hc, LibAccB3Cube.pow_add']
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (LibAccClosedArith.one_le_pow (Nat.le_succ 1) c))

/-- 2^a ≤ 2^b ⇒ a ≤ b. -/
theorem pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have e : 2 ^ b < 2 ^ (b + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_add_of_pos_right (LibAccClosedArith.one_le_pow (Nat.le_succ 1) b)
    exact absurd (Nat.lt_of_lt_of_le e (Nat.le_trans (pow2_mono hlt) h)) (Nat.lt_irrefl _)

/-- the separated family on block i. -/
def famE (w u i K : Nat) : List (Nat → Bool) := LibAccMcsp.mapB (zOf w u i) (allB (w * K))

theorem pw_famE (K w u i : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1) :
    PW (LibAccW5.SubO (inBi (w + u) i) (edB K (w + u))) (famE w u i K) :=
  pw_map (fun a b : List Bool => a ≠ b ∧ a.length = w * K ∧ b.length = w * K)
    (fun z1 z2 => ∃ y, edB K (w + u) (LibAccNechAF.mix (inBi (w + u) i) y z1) ≠ edB K (w + u) (LibAccNechAF.mix (inBi (w + u) i) y z2))
    (zOf w u i) (fun a b h => sub_diff K w u i hw hu hi a b h.2.1 h.2.2 h.1) (allB (w * K))
    (pw_imp _ _ _ (fun a b ha hb h => ⟨h, allB_len _ a ha, allB_len _ b hb⟩) (pw_allB (w * K)))

theorem len_famE (w u i K : Nat) : (famE w u i K).length = 2 ^ (w * K) := by
  unfold famE; rw [len_map, len_allB]

/-- **ED has no local oracle formula of small fan-in.** -/
theorem ed_no_local (K w u ℓ : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (O : List Bool → Bool) (l : OFL)
    (h : AndOrc ℓ l) (hF : ∀ x, evO O x (OF.andG l) = edB K (w + u) x) :
    w * K * (K + 1) ≤ ℓ * (ℓ * lenOL l) + (K + 1) :=
  match w5_total (w + u) ℓ (K + 1) O l h (edB K (w + u)) hF (fun i => famE w u i K)
      (fun i hi => pw_famE K w u i hw hu hi) with
  | ⟨d, hd, hs⟩ =>
    have hle : ∀ i, i < K + 1 → w * K ≤ d i := fun i hi => pow2_le (by rw [← len_famE w u i K]; exact hd i hi)
    have hsum : ∀ m, m ≤ K + 1 → sI (fun _ => w * K) m ≤ sI d m := fun m => by
      induction m with
      | zero => intro _; exact Nat.le_refl 0
      | succ m ih => intro hm; exact Nat.add_le_add (ih (Nat.le_of_succ_le hm)) (hle m hm)
    have hc : sI (fun _ => w * K) (K + 1) = w * K * (K + 1) := by
      have := sI_mul (w * K) (fun _ => 1) (K + 1)
      rw [sI_one] at this
      exact (sI_congr _ _ (fun _ => (Nat.mul_one _).symm) (K + 1)).trans (this.trans rfl)
    Nat.le_trans (Nat.le_of_eq hc.symm) (Nat.le_trans (hsum (K + 1) (Nat.le_refl _)) hs)

end LibAccEdNoLocal

#print axioms LibAccEdNoLocal.pow_lt2
#print axioms LibAccEdNoLocal.pow2_mono
#print axioms LibAccEdNoLocal.pow2_le
#print axioms LibAccEdNoLocal.pw_famE
#print axioms LibAccEdNoLocal.len_famE
#print axioms LibAccEdNoLocal.ed_no_local
