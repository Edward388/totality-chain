/-
  lib/acc/AccMod6Sym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 151: a symmetric MOD_6
  gate of degree 3 that computes AND_27 on the acceptance side. With c = cnt0 x n (the number of false inputs) and
  pv c = 3c + C(c,2) + 5 C(c,3) — as a polynomial in the negated literals this is 3e1 + e2 + 5e3, so the gate reads
  ANDs of at most 3 literals — 6 divides pv c exactly when c = 0, for every c ≤ 27 (chk27, by evaluation), hence the
  gate computes AND_n for n ≤ 27 (mod6_sym). Over a prime p a degree-3 gate gives only n ≤ 3(p−1) (and_deg), and the
  exact symmetric search (symmod.py) gives max n = 3, 6, 27 for p = 2, 3 and the modulus 6: the
  Barrington–Beigel–Rudich gain at degree 3 (wall W33).
    ch, pv, chk, chk27, chk_ok, pv_zero, mod6_sym
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndMod6

namespace LibAccMod6Sym
open LibMod LibAccModOr LibAccMod6Cheap

/-- binomial coefficient. -/
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

def pv (c : Nat) : Nat := 3 * c + ch c 2 + 5 * ch c 3

def chk : Nat → Bool
  | 0 => true
  | c + 1 => !(Nat.beq (md 6 (pv (c + 1))) 0) && chk c

set_option maxRecDepth 200000 in
theorem chk27 : chk 27 = true := by decide

theorem chk_ok : ∀ N, chk N = true → ∀ c, c ≤ N → md 6 (pv c) = 0 → c = 0
  | 0, _, c, hc, _ => Nat.le_antisymm hc (Nat.zero_le c)
  | N + 1, h, c, hc, hz => by
    have h' : (!(Nat.beq (md 6 (pv (N + 1))) 0) && chk N) = true := h
    match hb : Nat.beq (md 6 (pv (N + 1))) 0, hN : chk N with
    | false, true =>
      match Nat.lt_or_ge c (N + 1) with
      | Or.inl hl => exact chk_ok N hN c (Nat.le_of_lt_succ hl) hz
      | Or.inr hg =>
        have e : c = N + 1 := Nat.le_antisymm hc hg
        rw [e] at hz
        rw [hz, LibAccModFlip.beq_self] at hb
        exact Bool.noConfusion hb
    | true, _ =>
      rw [hb] at h'
      exact Bool.noConfusion h'
    | false, false =>
      rw [hb, hN] at h'
      exact Bool.noConfusion h'

theorem pv_zero : md 6 (pv 0) = 0 := rfl

/-- **A degree-3 symmetric MOD_6 gate computes AND_n for n ≤ 27.** -/
theorem mod6_sym (x : Nat → Bool) (n : Nat) (hn : n ≤ 27) : md 6 (pv (cnt0 x n)) = 0 ↔ andN x n = true :=
  ⟨fun h => (cnt_zero x n).mp (chk_ok 27 chk27 _ (Nat.le_trans (cnt_le x n) hn) h),
   fun h => by rw [(cnt_zero x n).mpr h]; exact pv_zero⟩

end LibAccMod6Sym

#print axioms LibAccMod6Sym.chk27
#print axioms LibAccMod6Sym.chk_ok
#print axioms LibAccMod6Sym.pv_zero
#print axioms LibAccMod6Sym.mod6_sym
