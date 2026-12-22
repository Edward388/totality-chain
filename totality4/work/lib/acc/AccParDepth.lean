/-
  lib/acc/AccParDepth.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 188 (wall W35b, KW depth):
  the exact De Morgan depth of parity on 2^j variables is 2j. The balanced formula pf has depth 2j (db_pf), and any
  formula of depth d computing it has 4^j ≤ 2^d leaves (khrap_par with lv_le_pow), hence 2j ≤ d (par_depth_exact):
  the Karchmer-Wigderson game for parity needs exactly 2·log n rounds.
    db_mono, db_pf, pow_lt, pow_le_cancel, four_pow, par_depth_exact
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParForm

namespace LibAccParDepth
open LibAccSubbot LibAccSubbotDepth LibAccKhrapPar LibAccParForm

theorem db_mono : ∀ (F : BF) (d e : Nat), DB F d → d ≤ e → DB F e
  | .lit _ _, _, _, _, _ => trivial
  | .and _ _, 0, _, h, _ => False.elim h
  | .or _ _, 0, _, h, _ => False.elim h
  | .and _ _, _ + 1, 0, _, hde => absurd hde (Nat.not_succ_le_zero _)
  | .or _ _, _ + 1, 0, _, hde => absurd hde (Nat.not_succ_le_zero _)
  | .and f g, d + 1, e + 1, h, hde => ⟨db_mono f d e h.1 (Nat.le_of_succ_le_succ hde), db_mono g d e h.2 (Nat.le_of_succ_le_succ hde)⟩
  | .or f g, d + 1, e + 1, h, hde => ⟨db_mono f d e h.1 (Nat.le_of_succ_le_succ hde), db_mono g d e h.2 (Nat.le_of_succ_le_succ hde)⟩

theorem db_pf : ∀ (j o : Nat) (c : Bool), DB (pf o j c) (2 * j)
  | 0, _, _ => trivial
  | j + 1, o, true => by
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by lib_nat
    rw [e]
    have h1 := db_pf j o true
    have h2 := db_pf j (o + 2 ^ j) false
    have h3 := db_pf j o false
    have h4 := db_pf j (o + 2 ^ j) true
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  | j + 1, o, false => by
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by lib_nat
    rw [e]
    have h1 := db_pf j o true
    have h2 := db_pf j (o + 2 ^ j) true
    have h3 := db_pf j o false
    have h4 := db_pf j (o + 2 ^ j) false
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem pow_lt : ∀ (a b : Nat), a < b → 2 ^ a < 2 ^ b
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | a, b + 1, h => by
    show 2 ^ a < 2 ^ b * 2
    match Nat.lt_or_ge a b with
    | Or.inl hab =>
      have := pow_lt a b hab
      exact Nat.lt_of_lt_of_le this (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_succ 1)))
    | Or.inr hba =>
      have hab : a = b := Nat.le_antisymm (Nat.le_of_lt_succ h) hba
      rw [hab]
      have hp := pow_pos2 b
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) (Nat.le_of_eq (by generalize 2 ^ b = t; lib_nat))

theorem pow_le_cancel (a b : Nat) (h : 2 ^ a ≤ 2 ^ b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | Or.inr hge => hge
  | Or.inl hlt => absurd (Nat.lt_of_le_of_lt h (pow_lt b a hlt)) (Nat.lt_irrefl _)

theorem four_pow : ∀ j : Nat, 4 ^ j = 2 ^ (2 * j)
  | 0 => rfl
  | j + 1 => by
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by lib_nat
    rw [e]
    show 4 ^ j * 4 = 2 ^ (2 * j) * 2 * 2
    rw [four_pow j]
    generalize 2 ^ (2 * j) = t
    lib_nat

/-- **Parity of 2^j variables has De Morgan depth exactly 2j.** -/
theorem par_depth_exact (j : Nat) :
    DB (pf 0 j true) (2 * j) ∧
    (∀ (F : BF) (d : Nat), (∀ v : List Bool, v.length = 2 ^ j → ev (gt v) F = pv v) → DB F d → 2 * j ≤ d) := by
  refine ⟨db_pf j 0 true, fun F d hF hd => ?_⟩
  have h1 := (par_exact j).2.2 F hF
  have h2 := lv_le_pow F d hd
  rw [four_pow] at h1
  exact pow_le_cancel _ _ (Nat.le_trans h1 h2)

end LibAccParDepth

#print axioms LibAccParDepth.db_mono
#print axioms LibAccParDepth.db_pf
#print axioms LibAccParDepth.pow_lt
#print axioms LibAccParDepth.pow_le_cancel
#print axioms LibAccParDepth.four_pow
#print axioms LibAccParDepth.par_depth_exact
