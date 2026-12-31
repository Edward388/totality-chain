/-
  lib/acc/AccW5Need.lean — T46 shared library, P vs NP cell 5' (round 1534, corrected in round 1542). The exact lower
  bound that closes S5-d, stated for W5-STCONN itself. NeedW5 M: for every K, C and d0 there are t and m >= 1 such
  that no CompG (AccG M) circuit computes width-5 reachability on m^(t+1) layers with depth (t+1) d0 and
  2^t (t+1) C m^(K+t) wires. need_pow and pow_need: NeedW5 M is exactly PowLB (CompG (AccG M)) 1 0 0, the one
  hypothesis of window 5's w5_not_inAccD; w5_nopoly: under NeedW5 no polynomial-size family of fixed depth exists.
  CntCirc and NeedCnt state the same bound for count mod 4. NeedCnt is REFUTED for the models in use: round 1535
  (LibAccCnt4Easy.not_need) shows NOT NeedCnt M whenever 4 divides M, which holds for M = M'! with M' >= 4. It is
  kept only as the definition that not_need refutes, and as the target of cnt_of_comp (every W5 circuit gives a
  count-mod-4 circuit), which is true but gives no lower bound.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Lit
import lib.acc.AccMagGapWindow
namespace LibAccW5Need
set_option autoImplicit false
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG w5_magG)
open LibAccW5Lit (dr cnt4 cnt_comp)
open LibAccMagGapWindow (pw_add)

def CntCirc (M n D W : Nat) : Prop :=
  ∃ C : List (Lay × Nat), okC (2 * n) C ∧ lastK (2 * n) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧ gok (AccG M) C ∧
    ∀ (x : Nat → Bool) (b : Nat), b < 4 → upG (strip C) (fun j => bI (dr x j)) (5 * 0 + b) = bI (Nat.beq b (cnt4 x n))

/-- REFUTED when 4 divides M (round 1535, LibAccCnt4Easy.not_need); not a target. -/
def NeedCnt (M : Nat) : Prop :=
  ∀ K C d0 : Nat, ∃ t m : Nat, 2 ≤ m ∧ ¬ CntCirc M (m ^ (t + 1)) ((t + 1) * d0) (2 ^ t * (t + 1) * (C * m ^ (K + t)))

theorem two_le_pow (m : Nat) (hm : 2 ≤ m) : ∀ t, 2 ≤ m ^ (t + 1)
  | 0 => by show 2 ≤ 1 * m; rw [Nat.one_mul]; exact hm
  | t + 1 => by
    show 2 ≤ m ^ (t + 1) * m
    exact Nat.le_trans (two_le_pow m hm t) (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) hm))

/-- every W5 circuit gives a count-mod-4 circuit (n >= 2). -/
theorem cnt_of_comp (M : Nat) (hM : 0 < M) (n D W : Nat) (hn : 2 ≤ n) (hC : CompG (AccG M) n D W) : CntCirc M n D W :=
  match Nat.le.dest hn with
  | ⟨L, hL⟩ => by
    have e : n = L + 2 := by rw [← hL, Nat.add_comm]
    subst e
    exact cnt_comp M hM L D W hC

/-- the S5-d target, stated for W5-STCONN itself. -/
def NeedW5 (M : Nat) : Prop :=
  ∀ K C d0 : Nat, ∃ t m : Nat, 1 ≤ m ∧ ¬ CompG (AccG M) (m ^ (t + 1)) ((t + 1) * d0) (2 ^ t * (t + 1) * (C * m ^ (K + t)))

theorem wexp (C K m t : Nat) : (1 + 1) ^ t * (t + 1) * ((C + 0) * m ^ K * m ^ t) = 2 ^ t * (t + 1) * (C * m ^ (K + t)) := by
  rw [pw_add m K t]
  show 2 ^ t * (t + 1) * (C * m ^ K * m ^ t) = 2 ^ t * (t + 1) * (C * (m ^ K * m ^ t))
  generalize m ^ K = A
  generalize m ^ t = B
  generalize 2 ^ t * (t + 1) = P
  lib_nat


/-- **need_pow**: NeedW5 M gives PowLB for W5-STCONN with ACC gates of modulus M. -/
theorem need_pow (M : Nat) (hN : NeedW5 M) : LibAccAmpW5.PowLB (CompG (AccG M)) 1 0 0 := fun C k d0 =>
  match hN k C d0 with
  | ⟨t, m, hm, hno⟩ => ⟨t, m, hm, fun hC => hno (by rw [← wexp C k m t]; exact hC)⟩

/-- **pow_need**: and conversely, so NeedW5 M is exactly what PowLB asks. -/
theorem pow_need (M : Nat) (hP : LibAccAmpW5.PowLB (CompG (AccG M)) 1 0 0) : NeedW5 M := fun K C d0 =>
  match hP C K d0 with
  | ⟨t, m, hm, hno⟩ => ⟨t, m, hm, fun hC => hno (by rw [wexp C K m t]; exact hC)⟩

/-- **w5_nopoly**: under NeedW5 M, W5-STCONN has no polynomial-size CompG (AccG M) family of fixed depth d0. -/
theorem w5_nopoly (M : Nat) (hN : NeedW5 M) (C k d0 : Nat) (hk : 1 ≤ k) :
    ¬ LibAccAmpW5.Poly (CompG (AccG M)) C k d0 :=
  w5_magG (AccG M) (need_pow M hN) C k d0 hk

end LibAccW5Need

#print axioms LibAccW5Need.two_le_pow
#print axioms LibAccW5Need.cnt_of_comp
#print axioms LibAccW5Need.wexp
#print axioms LibAccW5Need.need_pow
#print axioms LibAccW5Need.pow_need
#print axioms LibAccW5Need.w5_nopoly
