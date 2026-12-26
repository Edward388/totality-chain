import lib.Pigeonhole
import lib.acc.AccCode3
import lib.acc.AccDep2Sep
/-
  lib/acc/AccSpanLe.lean — T46 shared library, P vs NP cell 5' (round 441, Smolensky lemma part 5: spanning count).
  A map onto [0, K) from [0, N) forces K ≤ N (surj_le; the preimages are found by the bounded search fnd, no choice,
  then LibPigeonhole.inj_le). With base-3 codes: if every function on K points is, mod 3, a linear combination of M
  fixed functions b_0 .. b_{M-1}, then K ≤ M (span_le).
    fnd_le, fnd_spec, surj_le, pow3_pos, pow3_lt, le_of_pow3, gsum_mdc, span_le
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSpanLe
open LibMod
open LibAccDep2Sep (gsum)
open LibAccCode3 (dec enc dec_enc enc_dec enc_lt enc_congr)

def fnd (f : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => cond (Nat.beq (f (fnd f v N)) v) (fnd f v N) N

theorem fnd_le (f : Nat → Nat) (v : Nat) : ∀ N, fnd f v N ≤ N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    show cond (Nat.beq (f (fnd f v N)) v) (fnd f v N) N ≤ N + 1
    cases Nat.beq (f (fnd f v N)) v with
    | true => exact Nat.le_succ_of_le (fnd_le f v N)
    | false => exact Nat.le_succ N

theorem fnd_spec (f : Nat → Nat) (v : Nat) : ∀ N, (∃ j, j < N ∧ f j = v) → fnd f v N < N ∧ f (fnd f v N) = v
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | N + 1, ⟨j, hj, e⟩ => by
    show cond (Nat.beq (f (fnd f v N)) v) (fnd f v N) N < N + 1 ∧ f (cond (Nat.beq (f (fnd f v N)) v) (fnd f v N) N) = v
    cases eb : Nat.beq (f (fnd f v N)) v with
    | true => exact ⟨Nat.lt_succ_of_le (fnd_le f v N), Nat.eq_of_beq_eq_true eb⟩
    | false =>
      refine ⟨Nat.lt_succ_self N, ?_⟩
      match Nat.lt_or_ge j N with
      | .inl l =>
        have ih := (fnd_spec f v N ⟨j, l, e⟩).2
        rw [ih, LibMod.beq_self] at eb
        exact Bool.noConfusion eb
      | .inr g =>
        have : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
        subst this
        exact e

/-- **A map onto [0, K) from [0, N) forces K ≤ N.** -/
theorem surj_le (N K : Nat) (f : Nat → Nat) (hf : ∀ i, i < K → ∃ j, j < N ∧ f j = i) : K ≤ N :=
  LibPigeonhole.inj_le K N (fun i => fnd f i N) (fun i hi => (fnd_spec f i N (hf i hi)).1)
    (fun i j hi hj e => by
      have a := (fnd_spec f i N (hf i hi)).2
      have b := (fnd_spec f j N (hf j hj)).2
      have e' : fnd f i N = fnd f j N := e
      calc i = f (fnd f i N) := a.symm
        _ = f (fnd f j N) := congrArg f e'
        _ = j := b)

theorem pow3_pos : ∀ K, 0 < 3 ^ K
  | 0 => Nat.zero_lt_one
  | K + 1 => Nat.mul_pos (pow3_pos K) (by decide : 0 < 3)

theorem pow3_lt (M : Nat) : ∀ K, M < K → 3 ^ M < 3 ^ K
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    have step : 3 ^ K < 3 ^ (K + 1) := by
      show 3 ^ K < 3 ^ K * 3
      have e : 3 ^ K * 3 = 3 ^ K + 3 ^ K * 2 := by
        generalize 3 ^ K = a
        lib_nat
      rw [e]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (pow3_pos K) (by decide : 0 < 2))
    match Nat.lt_or_ge M K with
    | .inl l => exact Nat.lt_trans (pow3_lt M K l) step
    | .inr g =>
      have : M = K := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [this]
      exact step

theorem le_of_pow3 (K M : Nat) (h : 3 ^ K ≤ 3 ^ M) : K ≤ M :=
  match Nat.lt_or_ge M K with
  | .inl l => absurd h (Nat.not_le_of_gt (pow3_lt M K l))
  | .inr g => g

theorem gsum_mdc : ∀ (M : Nat) (f g : Nat → Nat), (∀ m, m < M → md 3 (f m) = md 3 (g m)) →
    md 3 (gsum f M) = md 3 (gsum g M)
  | 0, _, _, _ => rfl
  | M + 1, f, g, h => by
    show md 3 (gsum f M + f M) = md 3 (gsum g M + g M)
    rw [md_add (by decide : 0 < 3), gsum_mdc M f g (fun m hm => h m (Nat.lt_succ_of_lt hm)),
      h M (Nat.lt_succ_self M), ← md_add (by decide : 0 < 3)]

/-- **Spanning count: if every function on K points is a combination of M functions mod 3, then K ≤ M.** -/
theorem span_le (K M : Nat) (b : Nat → Nat → Nat)
    (h : ∀ g : Nat → Nat, ∃ c : Nat → Nat, ∀ k, k < K → md 3 (g k) = md 3 (gsum (fun m => c m * b m k) M)) :
    K ≤ M := by
  apply le_of_pow3
  apply surj_le (3 ^ M) (3 ^ K) (fun j => enc (fun k => gsum (fun m => dec j m * b m k) M) K)
  intro i hi
  match h (dec i) with
  | ⟨c, hc⟩ =>
    refine ⟨enc c M, enc_lt M c, ?_⟩
    show enc (fun k => gsum (fun m => dec (enc c M) m * b m k) M) K = i
    rw [enc_congr K _ (dec i) (fun k hk => by
      rw [gsum_mdc M _ (fun m => c m * b m k) (fun m hm => by
        rw [dec_enc M c m hm, md_mul_l (by decide : 0 < 3)])]
      exact (hc k hk).symm)]
    exact enc_dec K i hi

end LibAccSpanLe

#print axioms LibAccSpanLe.fnd_le
#print axioms LibAccSpanLe.fnd_spec
#print axioms LibAccSpanLe.surj_le
#print axioms LibAccSpanLe.pow3_pos
#print axioms LibAccSpanLe.pow3_lt
#print axioms LibAccSpanLe.le_of_pow3
#print axioms LibAccSpanLe.gsum_mdc
#print axioms LibAccSpanLe.span_le
