/-
  lib/acc/AccW5ParF.lean — T46 shared library, P vs NP cell 5' (round 1598, route F12 step 5): a W5 circuit of ACC
  gates of modulus 3 gives a parity formula in the shape Smolensky's bound asks for. If CompG (AccG 3) (m + 2) D W,
  then there are K and an AF formula F with all MOD gates of modulus 3, AND/OR fan-in at most K, depth at most 1 + 3D,
  size at most (67 (W + 1))^D, computing the parity of x 0, …, x (m + 1) (w5_parF). On a list y of length m + 2 read
  as an assignment, F gives parX y (par_asg).
  Route: the parity automaton (pf, run_par) through AccW5Dfa.dfa_comp, input literals for dr (lit, lit_ev), and the
  translation of AccCircAF2/AccCircAF3.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircAF3
import lib.acc.AccW5Dfa
import lib.acc.AccF3Par
import lib.acc.AccEwParam

namespace LibAccW5ParF
open Found.Pnp815 LibMod LibAccGateAF LibAccCircAF LibAccCircAF2 LibAccCircAF3
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Lit (dr)
open LibAccW5Dfa (run dfa_comp)
open LibAccF3Ap (ModP3)
open LibAccEwAF3 (FanK)
open LibAccF3Par (parX)
open LibAccEwAF2 (asgB)

/-- the parity automaton (states 0 and 1). -/
def pf (_ : Nat) (u : Bool) (a : Nat) : Nat := cond u (1 - a) a

theorem pf_lt (l : Nat) (u : Bool) (a : Nat) (ha : a < 5) : pf l u a < 5 := by
  cases u
  · exact ha
  · exact Nat.lt_of_le_of_lt (Nat.sub_le 1 a) (by decide)

/-- the parity of x 0, …, x (n − 1). -/
def parN (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (parN x n) (x n)

theorem run_par (x : Nat → Bool) : ∀ n, run pf x 0 n = bI (parN x n)
  | 0 => rfl
  | n + 1 => by
    show pf n (x n) (run pf x 0 n) = bI (xor (parN x n) (x n))
    rw [run_par x n]
    show cond (x n) (1 - bI (parN x n)) (bI (parN x n)) = bI (xor (parN x n) (x n))
    cases x n <;> cases parN x n <;> rfl

theorem parN_shift (x : Nat → Bool) : ∀ n, parN x (n + 1) = xor (x 0) (parN (fun i => x (i + 1)) n)
  | 0 => by show xor false (x 0) = xor (x 0) false; cases x 0 <;> rfl
  | n + 1 => by
    show xor (parN x (n + 1)) (x (n + 1)) = xor (x 0) (xor (parN (fun i => x (i + 1)) n) (x (n + 1)))
    rw [parN_shift x n]
    cases x 0 <;> cases parN (fun i => x (i + 1)) n <;> cases x (n + 1) <;> rfl

/-- **the parity of a list read as an assignment.** -/
theorem par_asg : ∀ y : List Bool, parN (asgB y) y.length = parX y
  | [] => rfl
  | b :: u => by
    show parN (asgB (b :: u)) (u.length + 1) = xor b (parX u)
    rw [parN_shift]
    show xor b (parN (asgB u) u.length) = xor b (parX u)
    rw [par_asg u]

/-- the literal for input j of the doubled inputs dr. -/
def lit (j : Nat) : AF := cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j)))

theorem lit_ev (x : Nat → Bool) (j : Nat) : evA x (lit j) = dr x j := by
  show evA x (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j)))) =
    cond (Nat.beq (md 2 j) 0) (x (dv 2 j)) (!(x (dv 2 j)))
  cases Nat.beq (md 2 j) 0 <;> rfl

theorem lit_mp (j : Nat) : ModP3 (lit j) := by
  show ModP3 (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j))))
  cases Nat.beq (md 2 j) 0 <;> exact True.intro

theorem lit_fk (K j : Nat) : FanK K (lit j) := by
  show FanK K (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j))))
  cases Nat.beq (md 2 j) 0 <;> exact True.intro

theorem lit_dp (j : Nat) : dpA (lit j) ≤ 1 := by
  show dpA (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j)))) ≤ 1
  cases Nat.beq (md 2 j) 0 <;> exact Nat.zero_le 1

theorem lit_sz (j : Nat) : szA (lit j) ≤ 1 := by
  show szA (cond (Nat.beq (md 2 j) 0) (.var (dv 2 j)) (.neg (.var (dv 2 j)))) ≤ 1
  cases Nat.beq (md 2 j) 0
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

/-- the sum of the input ranges of the layers. -/
def rs : List (Lay × Nat) → Nat
  | [] => 0
  | ((R, _, _), _) :: L => R + rs L

theorem rle : ∀ (L : List (Lay × Nat)) (K : Nat), rs L ≤ K → RleK K L
  | [], _, _ => True.intro
  | ((R, _, _), _) :: L, K, h =>
    ⟨Nat.le_trans (Nat.le_add_right R (rs L)) h, rle L K (Nat.le_trans (Nat.le_add_left (rs L) R) h)⟩

theorem lenC_len : ∀ L : List (Lay × Nat), lenC L = len L
  | [] => rfl
  | _ :: L => by show lenC L + 1 = len L + 1; rw [lenC_len L]

/-- **a W5 circuit of ACC gates of modulus 3 gives a parity formula in Smolensky's shape.** -/
theorem w5_parF (m D W : Nat) (hC : CompG (AccG 3) (m + 2) D W) :
    ∃ (K : Nat) (F : AF), ModP3 F ∧ FanK K F ∧ dpA F ≤ 1 + 3 * D ∧ szA F ≤ (67 * (W + 1)) ^ D ∧
      ∀ x : Nat → Bool, evA x F = parN x (m + 2) := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := dfa_comp 3 (Nat.zero_lt_succ 2) m D W hC pf pf_lt 0 (by decide)
  have ho : 1 < lastK (2 * (m + 2)) C := by rw [h2]; decide
  refine ⟨6 + rs C, (tr2 C (inpL lit)).1 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mp_tr2 C (inpL lit) ⟨lit_mp, fun _ => mp_ffF, lit_mp⟩).1 1
  · exact (fk_tr2 (6 + rs C) (Nat.le_add_right 6 _) C (inpL lit) (rle C _ (Nat.le_add_left _ 6))
      ⟨lit_fk _, fun _ => ⟨Nat.zero_le _, True.intro⟩, lit_fk _⟩).1 1
  · have hd := (dp_tr2 C 1 (inpL lit) (Nat.le_refl 1) ⟨lit_dp, fun _ => Nat.le_refl 1, lit_dp⟩).1 1
    rw [lenC_len] at hd
    exact Nat.le_trans hd (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h3) 1)
  · have hs := (sz_tr2 C (2 * (m + 2)) 1 (inpL lit) h1 (Nat.le_refl 1)
      (fun t _ => ⟨lit_sz t, Nat.le_refl 1, lit_sz t⟩) 1 ho).1
    rw [Nat.one_mul, lenC_len] at hs
    have hb : 1 ≤ 67 * (W + 1) := Nat.le_trans (by decide : 1 ≤ 67 * 1) (Nat.mul_le_mul_left 67 (Nat.succ_le_succ (Nat.zero_le W)))
    exact Nat.le_trans hs (Nat.le_trans (LibAccSig3Poly.powL (Nat.mul_le_mul_left 67 (Nat.succ_le_succ h4)) (len C))
      (LibAccEwParam.pow_le_exp hb h3))
  · intro x
    have hc := circ_af2 (2 * (m + 2)) C h1 h5 x lit (dr x) (lit_ev x) 1 ho
    have e : upG (strip C) (fun t => bI (dr x t)) 1 = bI (Nat.beq 1 (run pf x 0 (m + 2))) := h6 x 1 (by decide)
    rw [hc, e, run_par]
    cases parN x (m + 2) <;> rfl

end LibAccW5ParF

#print axioms LibAccW5ParF.pf_lt
#print axioms LibAccW5ParF.run_par
#print axioms LibAccW5ParF.parN_shift
#print axioms LibAccW5ParF.par_asg
#print axioms LibAccW5ParF.lit_ev
#print axioms LibAccW5ParF.lit_mp
#print axioms LibAccW5ParF.lit_fk
#print axioms LibAccW5ParF.lit_dp
#print axioms LibAccW5ParF.lit_sz
#print axioms LibAccW5ParF.rle
#print axioms LibAccW5ParF.lenC_len
#print axioms LibAccW5ParF.w5_parF
