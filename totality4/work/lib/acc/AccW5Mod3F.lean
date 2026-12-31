/-
  lib/acc/AccW5Mod3F.lean — T46 shared library, P vs NP cell 5' (round 1634, route F12 for moduli 2^J, step 1): a W5
  circuit of ACC gates of modulus q = (k+1)^J (q >= 2) gives, for any automaton f with at most 5 states, one formula
  family F b (b < 5) in the shape of Smolensky's bound for prime powers: all MOD gates of modulus (k+1)^J, one AND/OR
  fan-in bound K >= J, 2, depth <= 1 + 3D, node count <= 3 (18 q^3 (W + 1))^D, and F b computes "the automaton ends
  in state b" on x 0, ..., x (m + 1) (w5_dfaFq; the parity case is AccW5ParQ.w5_parFq). With the counter modulo 3
  (f3, states 0, 1, 2) the three formulas compute the residue indicators [|y| = r (mod 3)] on lists y of length m + 2
  (run_asg, cyc_md, w5_mod3Fq), the target of AccMod3Pow2.mod3_lower2pw.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5ParQ
import lib.acc.AccModqTarget
import lib.acc.AccMod3Lower2

namespace LibAccW5Mod3F
open Found.Pnp815 LibMod LibAccGateAF LibAccCircQ LibAccCircQ2 LibAccCircQ3 LibAccW5ParF LibAccW5ParQ
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Lit (dr)
open LibAccW5Dfa (run dfa_comp)
open LibAccTPp (ModPpw)
open LibAccEwAF3 (FanK)
open LibAccT9Size (wz)
open LibAccEwAF2 (asgB)

/-- **a W5 circuit of modulus (k+1)^J gives one formula per final state of a 5-state automaton.** -/
theorem w5_dfaFq (k J m D W : Nat) (hq : 2 ≤ (k + 1) ^ J) (hC : CompG (AccG ((k + 1) ^ J)) (m + 2) D W)
    (f : Nat → Bool → Nat → Nat) (hf : ∀ l u a, a < 5 → f l u a < 5) :
    ∃ (K : Nat) (F : Nat → AF), J ≤ K ∧ 2 ≤ K ∧ ∀ b, b < 5 → ModPpw k J (F b) ∧ FanK K (F b) ∧ dpA (F b) ≤ 1 + 3 * D ∧
      wz (F b) ≤ 3 * (18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J * (W + 1)) ^ D ∧
      ∀ x : Nat → Bool, evA x (F b) = Nat.beq b (run f x 0 (m + 2)) := by
  generalize hQ : (k + 1) ^ J = q at hq hC
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := dfa_comp q hq0 m D W hC f hf 0 (by decide)
  have hK3 : 3 ≤ q + q + 3 + J + rs C := Nat.le_trans (Nat.le_add_left 3 (q + q))
    (Nat.le_trans (Nat.le_add_right _ J) (Nat.le_add_right _ _))
  have hKq : q + q ≤ q + q + 3 + J + rs C := Nat.le_trans (Nat.le_add_right _ 3)
    (Nat.le_trans (Nat.le_add_right _ J) (Nat.le_add_right _ _))
  refine ⟨q + q + 3 + J + rs C, fun b => (trQ q C (inpQ lit)).1 1 b,
    Nat.le_trans (Nat.le_add_left J (q + q + 3)) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 (q + q)))
      (Nat.le_trans (Nat.le_add_right _ J) (Nat.le_add_right _ _)), fun b hb => ?_⟩
  have ho : b < lastK (2 * (m + 2)) C := by rw [h2]; exact Nat.lt_of_lt_of_le hb (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hQ]
    exact (mpQ_trQ k J C (inpQ lit) (inp_mp k J)).1 1 b
  · exact (fkQ_trQ _ q hK3 hKq C (inpQ lit) (rle C _ (Nat.le_add_left _ _)) (inp_fk _)).1 1 b
  · have hd := (dpQ_trQ q C 1 (inpQ lit) (Nat.le_refl 1) inp_dp).1 1 b
    rw [lenC_len] at hd
    exact Nat.le_trans hd (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h3) 1)
  · have hs := ((wzQ_trQ q hq0 C (2 * (m + 2)) 3 (inpQ lit) h1 (by decide) (inp_wz _)) b ho).1 1
    rw [lenC_len] at hs
    have hb1 : 1 ≤ 18 * q * q * q * (W + 1) := Nat.le_trans (by decide : 1 ≤ 18 * 1 * 1 * 1 * 1)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18 hq0) hq0) hq0)
        (Nat.succ_le_succ (Nat.zero_le W)))
    exact Nat.le_trans hs (Nat.mul_le_mul_left 3 (Nat.le_trans (LibAccSig3Poly.powL
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ h4)) (len C)) (LibAccEwParam.pow_le_exp hb1 h3)))
  · intro x
    have hc := circ_q q hq (2 * (m + 2)) C h1 h5 x lit (dr x) (lit_ev x) b ho
    have e : upG (strip C) (fun t => bI (dr x t)) b = bI (Nat.beq b (run f x 0 (m + 2))) := by
      have := h6 x b hb
      rw [Nat.mul_zero, Nat.zero_add] at this
      exact this
    rw [hc, e]
    have hbq : ∀ c : Bool, md q (bI c) = bI c := fun c =>
      md_of_lt hq0 (Nat.lt_of_le_of_lt (show bI c ≤ 1 by cases c <;> decide)
        (Nat.lt_of_lt_of_le (by decide : 1 < 2) hq))
    rw [hbq]
    cases Nat.beq b (run f x 0 (m + 2)) <;> rfl

/-- the counter modulo 3. -/
def c3 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ + 2 => 0

def f3 (_ : Nat) (u : Bool) (a : Nat) : Nat := cond u (c3 a) a

theorem c3_lt : ∀ a, c3 a < 3
  | 0 => by decide
  | 1 => by decide
  | n + 2 => show 0 < 3 by decide

theorem f3_lt (l : Nat) (u : Bool) (a : Nat) (ha : a < 5) : f3 l u a < 5 := by
  cases u
  · exact ha
  · exact Nat.lt_of_lt_of_le (c3_lt a) (by decide)

/-- the residue of n modulo 3, counted. -/
def cyc : Nat → Nat
  | 0 => 0
  | n + 1 => c3 (cyc n)

theorem cyc_lt : ∀ n, cyc n < 3
  | 0 => by decide
  | n + 1 => c3_lt (cyc n)

theorem cyc_three (n : Nat) : cyc (n + 3) = cyc n := by
  show c3 (c3 (c3 (cyc n))) = cyc n
  have h := cyc_lt n
  generalize cyc n = a at h ⊢
  match a, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | a + 3, h => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero a)

theorem cyc_md : ∀ n, cyc n = md 3 n
  | 0 => (LibAccMod3Lower2.md3_lt 0 (by decide)).symm
  | 1 => (LibAccMod3Lower2.md3_lt 1 (by decide)).symm
  | 2 => (LibAccMod3Lower2.md3_lt 2 (by decide)).symm
  | n + 3 => by
    rw [cyc_three, cyc_md n]
    show md 3 n = md 3 (n + 3 * 1)
    rw [md_add_mul (Nat.succ_pos 2) n 1]

/-- reading the first letter. -/
theorem run_shift (x : Nat → Bool) (s : Nat) : ∀ n, run f3 x s (n + 1) = run f3 (fun i => x (i + 1)) (f3 0 (x 0) s) n
  | 0 => rfl
  | n + 1 => by
    show f3 (n + 1) (x (n + 1)) (run f3 x s (n + 1)) = f3 n (x (n + 1)) (run f3 (fun i => x (i + 1)) (f3 0 (x 0) s) n)
    rw [run_shift x s n]
    rfl

theorem f3_cyc (u : Bool) (a : Nat) : f3 0 u (cyc a) = cyc (a + cond u 1 0) := by
  cases u <;> rfl

/-- **the counter on a list read as an assignment.** -/
theorem run_asg : ∀ (y : List Bool) (a : Nat), run f3 (asgB y) (cyc a) y.length = cyc (a + LibAccModqTarget.cntB y)
  | [], a => rfl
  | b :: u, a => by
    show run f3 (asgB (b :: u)) (cyc a) (u.length + 1) = cyc (a + cond b (LibAccModqTarget.cntB u + 1) (LibAccModqTarget.cntB u))
    rw [run_shift]
    show run f3 (asgB u) (f3 0 b (cyc a)) u.length = _
    rw [f3_cyc, run_asg u]
    cases b
    · rfl
    · show cyc (a + 1 + LibAccModqTarget.cntB u) = cyc (a + (LibAccModqTarget.cntB u + 1))
      rw [show a + 1 + LibAccModqTarget.cntB u = a + (LibAccModqTarget.cntB u + 1) by lib_nat]

/-- **a W5 circuit of modulus (k+1)^J gives the three residue indicators modulo 3.** -/
theorem w5_mod3Fq (k J m D W : Nat) (hq : 2 ≤ (k + 1) ^ J) (hC : CompG (AccG ((k + 1) ^ J)) (m + 2) D W) :
    ∃ (K : Nat) (F : Nat → AF), J ≤ K ∧ 2 ≤ K ∧ ∀ r, r < 3 → ModPpw k J (F r) ∧ FanK K (F r) ∧ dpA (F r) ≤ 1 + 3 * D ∧
      wz (F r) ≤ 3 * (18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J * (W + 1)) ^ D ∧
      ∀ y : List Bool, y.length = m + 2 → evA (asgB y) (F r) = Nat.beq (md 3 (LibAccModqTarget.cntB y)) r := by
  obtain ⟨K, F, hJ, hK, hF⟩ := w5_dfaFq k J m D W hq hC f3 f3_lt
  refine ⟨K, F, hJ, hK, fun r hr => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hF r (Nat.lt_of_lt_of_le hr (by decide))
  refine ⟨a1, a2, a3, a4, fun y hy => ?_⟩
  rw [a5, ← hy]
  have h0 := run_asg y 0
  rw [Nat.zero_add] at h0
  show Nat.beq r (run f3 (asgB y) (cyc 0) y.length) = _
  rw [h0, cyc_md]
  generalize md 3 (LibAccModqTarget.cntB y) = c
  cases h : Nat.beq r c with
  | true => rw [Nat.eq_of_beq_eq_true h, LibAccModqTarget.beqT]
  | false =>
    cases h' : Nat.beq c r with
    | true => rw [Nat.eq_of_beq_eq_true h', LibAccModqTarget.beqT] at h; exact absurd h (by decide)
    | false => rfl

end LibAccW5Mod3F

#print axioms LibAccW5Mod3F.w5_dfaFq
#print axioms LibAccW5Mod3F.c3_lt
#print axioms LibAccW5Mod3F.f3_lt
#print axioms LibAccW5Mod3F.cyc_lt
#print axioms LibAccW5Mod3F.cyc_three
#print axioms LibAccW5Mod3F.cyc_md
#print axioms LibAccW5Mod3F.run_shift
#print axioms LibAccW5Mod3F.f3_cyc
#print axioms LibAccW5Mod3F.run_asg
#print axioms LibAccW5Mod3F.w5_mod3Fq
