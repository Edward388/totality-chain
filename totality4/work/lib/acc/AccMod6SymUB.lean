/-
  lib/acc/AccMod6SymUB.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 152: the upper limit
  for symmetric MOD_6 gates. A symmetric gate of degree d is pS cs c = Σ_i cs_i C(c, i+1) in the number c of false
  inputs. If 6 divides C(N, i) for every 1 ≤ i ≤ d (and N > 0), the gate cannot compute AND_n for any n ≥ N
  (sym_ub): the input with exactly N false variables (xc N) is accepted. Instance: every degree-3 gate fails at
  n = 36 (sym3_ub, C(36,1), C(36,2), C(36,3) are multiples of 6), so with AccMod6Sym.mod6_sym the best degree-3
  gate computes AND_n for some n in [27, 36). The least such N is 6, 12, 36, 72 for d = 1, 2, 3, 4 (Kummer: the
  product of the next powers of 2 and 3 above d), quadratic in d — the BBR gain of a single gate is at most
  quadratic.
    pSo, pS, xc, pSo_N, cnt_lo, cnt_hi, sym_ub, ch36, sym3_ub
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod6Sym

namespace LibAccMod6SymUB
open LibMod LibAccModOr LibAccMod6Cheap LibAccMod6Sym

def pSo : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: l, o, c => a * ch c (o + 1) + pSo l (o + 1) c

def pS (cs : List Nat) (c : Nat) : Nat := pSo cs 0 c

/-- the input whose first c variables are false. -/
def xc (c : Nat) : Nat → Bool := fun i => Nat.ble c i

theorem pSo_N (N D : Nat) (hN : ∀ i, i < D → md 6 (ch N (i + 1)) = 0) :
    ∀ (cs : List Nat) (o : Nat), o + cs.length ≤ D → md 6 (pSo cs o N) = 0
  | [], _, _ => rfl
  | a :: l, o, h => by
    have h1 : o + 1 + l.length ≤ D := by
      have e : o + (l.length + 1) = o + 1 + l.length := by
        generalize l.length = q
        lib_nat
      rw [← e]
      exact h
    have ho : o < D := Nat.lt_of_lt_of_le (Nat.lt_succ_self o) (Nat.le_trans (Nat.le_add_right (o + 1) l.length) h1)
    show md 6 (a * ch N (o + 1) + pSo l (o + 1) N) = 0
    rw [md_add (by decide : 0 < 6), md_mul (by decide : 0 < 6), hN o ho, pSo_N N D hN l (o + 1) h1]
    show md 6 (md 6 (md 6 a * 0) + 0) = 0
    rw [Nat.mul_zero]
    rfl

theorem cnt_lo (c : Nat) : ∀ k, k ≤ c → cnt0 (xc c) k = k
  | 0, _ => rfl
  | k + 1, h => by
    show (match Nat.ble c k with | true => 0 | false => 1) + cnt0 (xc c) k = k + 1
    rw [LibAccModLit.ble_false c k h, cnt_lo c k (Nat.le_of_succ_le h)]
    exact Nat.add_comm 1 k

theorem cnt_hi (c : Nat) : ∀ r, cnt0 (xc c) (c + r) = c
  | 0 => cnt_lo c c (Nat.le_refl c)
  | r + 1 => by
    show (match Nat.ble c (c + r) with | true => 0 | false => 1) + cnt0 (xc c) (c + r) = c
    rw [LibAccModLit.ble_true c (c + r) (Nat.le_add_right c r), cnt_hi c r]
    exact Nat.zero_add c

/-- **A symmetric MOD_6 gate of degree d fails AND_n once n ≥ N with 6 | C(N, i) for all i ≤ d.** -/
theorem sym_ub (cs : List Nat) (N n : Nat) (hpos : 0 < N)
    (hN : ∀ i, i < cs.length → md 6 (ch N (i + 1)) = 0)
    (H : ∀ x, md 6 (pS cs (cnt0 x n)) = 0 ↔ andN x n = true) : n < N :=
  match Nat.lt_or_ge n N with
  | Or.inl h => h
  | Or.inr hge => by
    obtain ⟨r, hr⟩ := Nat.le.dest hge
    have hc : cnt0 (xc N) n = N := by
      rw [← hr]
      exact cnt_hi N r
    have hz : md 6 (pS cs (cnt0 (xc N) n)) = 0 := by
      rw [hc]
      exact pSo_N N cs.length hN cs 0 (Nat.le_of_eq (Nat.zero_add _))
    have hand := (H (xc N)).mp hz
    have h0 := LibAccDavBound.andN_at (xc N) n hand 0 (Nat.lt_of_lt_of_le hpos hge)
    have hf : xc N 0 = false := LibAccModLit.ble_false N 0 hpos
    rw [hf] at h0
    exact Bool.noConfusion h0

set_option maxRecDepth 200000 in
theorem ch36 : ∀ i, i < 3 → md 6 (ch 36 (i + 1)) = 0
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | i + 3, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 i))

/-- **Every symmetric degree-3 MOD_6 gate computing AND_n has n < 36.** -/
theorem sym3_ub (a b c n : Nat) (H : ∀ x, md 6 (pS [a, b, c] (cnt0 x n)) = 0 ↔ andN x n = true) : n < 36 :=
  sym_ub [a, b, c] 36 n (by decide) ch36 H

end LibAccMod6SymUB

#print axioms LibAccMod6SymUB.pSo_N
#print axioms LibAccMod6SymUB.cnt_lo
#print axioms LibAccMod6SymUB.cnt_hi
#print axioms LibAccMod6SymUB.sym_ub
#print axioms LibAccMod6SymUB.ch36
#print axioms LibAccMod6SymUB.sym3_ub
