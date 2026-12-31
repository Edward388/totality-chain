/-
  lib/ASigLower.lean — T46 shared library (lower abundancy bounds from minimal exponents):
    sg p m             1 + p + ... + p^m  (Nat)
    sg_closed          (p - 1) sg(p, m) + 1 = p^(m+1)
    sig_ratio          m ≤ a, σ(p^a) = S  ⇒  sg(p, m) · p^a ≤ S · p^m        (σ(p^a)/p^a is increasing in a)
    lowP, pmL, sgL     minimal exponents m_i ≤ a_i, prod p_i^(m_i), prod sg(p_i, m_i)
    sig_lower          σ(n) = S with sgL · n ≤ S · pmL
    not_perfect_lower  2 · pmL < sgL  ⇒  n is not perfect
    no_357s            3^a 5^b 7^c s^d (s > 7 prime, a, b, c ≥ 1) is not perfect
                       (Euler: a, c even ≥ 2;  13/9 · 6/5 · 57/49 > 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect371117
import lib.AOddPerfectNo3

namespace LibASigLower
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibAPowCycle

def sg (p : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => sg p m + p ^ (m + 1)

theorem sg_closed (P : Nat) : ∀ m, P * sg (P + 1) m + 1 = (P + 1) ^ (m + 1)
  | 0 => by show P * 1 + 1 = 1 * (P + 1); lib_nat
  | m + 1 => by
    show P * (sg (P + 1) m + (P + 1) ^ (m + 1)) + 1 = (P + 1) ^ (m + 1) * (P + 1)
    have ih := sg_closed P m
    have e : P * (sg (P + 1) m + (P + 1) ^ (m + 1)) + 1 = (P * sg (P + 1) m + 1) + P * (P + 1) ^ (m + 1) := by
      generalize sg (P + 1) m = u; generalize (P + 1) ^ (m + 1) = v; lib_nat
    rw [e, ih]; generalize (P + 1) ^ (m + 1) = v; lib_nat

theorem le_of_add_eq {X Y A B : Nat} (h : X + A = Y + B) (hBA : B ≤ A) : X ≤ Y := by
  obtain ⟨d, hd⟩ := Nat.le.dest hBA
  rw [← hd] at h
  have h' : (X + d) + B = Y + B := by rw [← h]; lib_nat
  exact Nat.le.intro (LibAOddPerfect357.add_cancel_r B _ _ h')

/-- **σ(p^a)/p^a is increasing in a.** -/
theorem sig_ratio {P : Nat} (hp : LibPrimePow.Prime (P + 1)) {m a S : Nat} (hma : m ≤ a)
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ a) = (S : Int)) :
    sg (P + 1) m * (P + 1) ^ a ≤ S * (P + 1) ^ m := by
  have hca := closed_nat hp a S hS
  have hcm := sg_closed P m
  have hP : 1 ≤ P := Nat.le_of_lt_succ hp.1
  obtain ⟨t, ht⟩ := Nat.le.dest hma
  have hpow : (P + 1) ^ m ≤ (P + 1) ^ a := by
    rw [← ht, pow_add_n]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (LibMobiusPow.pw_pos (Nat.succ_pos P) t))
  have e1 : P * (sg (P + 1) m * (P + 1) ^ a) + (P + 1) ^ a = (P + 1) ^ (m + 1) * (P + 1) ^ a := by
    rw [← hcm]; generalize sg (P + 1) m = u; generalize (P + 1) ^ a = v; lib_nat
  have e2 : P * (S * (P + 1) ^ m) + (P + 1) ^ m = (P + 1) * (P + 1) ^ a * (P + 1) ^ m := by
    rw [← hca]; generalize (P + 1) ^ m = v; lib_nat
  have e3 : (P + 1) ^ (m + 1) * (P + 1) ^ a = (P + 1) * (P + 1) ^ a * (P + 1) ^ m := by
    show (P + 1) ^ m * (P + 1) * (P + 1) ^ a = _
    generalize (P + 1) ^ m = u; generalize (P + 1) ^ a = v; lib_nat
  have h := le_of_add_eq (e1.trans (e3.trans e2.symm)) hpow
  exact Nat.le_of_mul_le_mul_left h hP

/-! ### Lists -/

def lowP : List (Nat × Nat) → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: L, m :: ms => m ≤ x.2 ∧ lowP L ms

def pmL : List (Nat × Nat) → List Nat → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | x :: L, m :: ms => (x.1 + 1) ^ m * pmL L ms

def sgL : List (Nat × Nat) → List Nat → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | x :: L, m :: ms => sg (x.1 + 1) m * sgL L ms

theorem mul4 {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := Nat.mul_le_mul h1 h2

/-- **Lower bound for σ(n) from minimal exponents.** -/
theorem sig_step (x : Nat × Nat) (L : List (Nat × Nat)) (m : Nat) (ms : List Nat) (hp : primesP (x :: L))
    (hd : distinctP (x :: L)) (hm : m ≤ x.2) (SL : Nat) (hSL : LibDivFun.sig intR 1 (nval L) = (SL : Int))
    (hle : sgL L ms * nval L ≤ SL * pmL L ms) :
    ∃ S : Nat, LibDivFun.sig intR 1 (nval (x :: L)) = (S : Int) ∧ sgL (x :: L) (m :: ms) * nval (x :: L) ≤ S * pmL (x :: L) (m :: ms) := by
  obtain ⟨Sx, hSx⟩ := sig_nat ((x.1 + 1) ^ x.2)
  have hr := sig_ratio hp.1 hm hSx
  refine ⟨Sx * SL, by rw [sig_cons x L hp hd, hSx, hSL]; rfl, ?_⟩
  show sg (x.1 + 1) m * sgL L ms * ((x.1 + 1) ^ x.2 * nval L) ≤ Sx * SL * ((x.1 + 1) ^ m * pmL L ms)
  have e1 : sg (x.1 + 1) m * sgL L ms * ((x.1 + 1) ^ x.2 * nval L)
      = (sg (x.1 + 1) m * (x.1 + 1) ^ x.2) * (sgL L ms * nval L) := by
    generalize sg (x.1 + 1) m = u; generalize sgL L ms = v; generalize (x.1 + 1) ^ x.2 = w; generalize nval L = z; lib_nat
  have e2 : Sx * SL * ((x.1 + 1) ^ m * pmL L ms) = (Sx * (x.1 + 1) ^ m) * (SL * pmL L ms) := by
    generalize (x.1 + 1) ^ m = w; generalize pmL L ms = z; lib_nat
  rw [e1, e2]
  exact mul4 hr hle

/-- **Lower bound for σ(n) from minimal exponents.** -/
theorem sig_lower (L : List (Nat × Nat)) : ∀ (ms : List Nat), primesP L → distinctP L → lowP L ms →
    ∃ S : Nat, LibDivFun.sig intR 1 (nval L) = (S : Int) ∧ sgL L ms * nval L ≤ S * pmL L ms := by
  induction L with
  | nil =>
    intro ms _ _ hl
    cases ms with
    | nil => exact ⟨1, LibHeckeSigmaRel.sig_one intR, Nat.le_refl _⟩
    | cons _ _ => exact hl.elim
  | cons x L ih =>
    intro ms hp hd hl
    cases ms with
    | nil => exact hl.elim
    | cons m ms =>
      obtain ⟨SL, hSL, hle⟩ := ih ms hp.2 hd.2 hl.2
      exact sig_step x L m ms hp hd hl.1 SL hSL hle

/-- **Not perfect when the minimal-exponent abundancy exceeds 2.** -/
theorem not_perfect_lower (L : List (Nat × Nat)) (ms : List Nat) (hp : primesP L) (hd : distinctP L) (hl : lowP L ms)
    (hb : 2 * pmL L ms < sgL L ms) : LibDivFun.sig intR 1 (nval L) ≠ 2 * ((nval L : Nat) : Int) := fun h => by
  obtain ⟨S, hS, hle⟩ := sig_lower L ms hp hd hl
  rw [hS] at h
  have hS2 : S = 2 * nval L := Int.ofNat.inj h
  rw [hS2] at hle
  have hn := nval_pos L
  have h1 : 2 * pmL L ms * nval L < sgL L ms * nval L := Nat.mul_lt_mul_of_pos_right hb hn
  have e : 2 * nval L * pmL L ms = 2 * pmL L ms * nval L := by
    generalize nval L = u; generalize pmL L ms = v; lib_nat
  rw [e] at hle
  exact absurd (Nat.lt_of_lt_of_le h1 hle) (Nat.lt_irrefl _)

/-! ### Application: 3^a 5^b 7^c s^d -/

theorem even_pos {a : Nat} (he : ∃ j, a = 2 * j) (h1 : 1 ≤ a) : 2 ≤ a := by
  obtain ⟨j, hj⟩ := he
  cases j with
  | zero => rw [hj] at h1; exact absurd h1 (by decide)
  | succ j => rw [hj]; exact Nat.le.intro (k := 2 * j) (by lib_nat)

/-- **No perfect number 3^a 5^b 7^c s^d with a, b, c ≥ 1 and s > 7 prime.** -/
theorem no_357s (a b c S d : Nat) (hs : LibPrimePow.Prime (S + 1)) (hS : 6 < S) (hSe : ∃ t, S = 2 * t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : LibDivFun.sig intR 1 (nval [(2, a), (4, b), (6, c), (S, d)])
      = 2 * ((nval [(2, a), (4, b), (6, c), (S, d)] : Nat) : Int)) : False := by
  have hp : primesP [(2, a), (4, b), (6, c), (S, d)] :=
    ⟨LibASigOrdPar.p3, LibAOddPerfect357.p5, LibAOddPerfect357.p7, hs, trivial⟩
  have hd : distinctP [(2, a), (4, b), (6, c), (S, d)] := LibAOddPerfectNo3.chain_distinct _
    ⟨(by decide : 2 < 4), (by decide : 4 < 6), hS, trivial⟩
  have ho : oddsP [(2, a), (4, b), (6, c), (S, d)] := ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, hSe, trivial⟩
  have he := euler_form _ hp hd ho h
  obtain ⟨ea, he2⟩ := LibAOddPerfect371117.euler3 0 rfl he
  -- the entry for 5: either special (then c even from the tail) or even
  have hc2 : 2 ≤ c := by
    cases he2 with
    | inl hs5 => exact even_pos hs5.2.1 hc
    | inr hs5 => exact even_pos (LibAOddPerfect371117.euler3 1 rfl hs5.2).1 hc
  have hbound : 2 * pmL [(2, a), (4, b), (6, c), (S, d)] [2, 1, 2, 0] < sgL [(2, a), (4, b), (6, c), (S, d)] [2, 1, 2, 0] := by
    show 2 * (3 ^ 2 * (5 ^ 1 * (7 ^ 2 * (1 * 1)))) < sg 3 2 * (sg 5 1 * (sg 7 2 * (1 * 1)))
    decide
  exact not_perfect_lower _ [2, 1, 2, 0] hp hd ⟨even_pos ea ha, hb, hc2, Nat.zero_le d, trivial⟩ hbound h

end LibASigLower

#print axioms LibASigLower.sg_closed
#print axioms LibASigLower.sig_ratio
#print axioms LibASigLower.sig_step
#print axioms LibASigLower.mul4
#print axioms LibASigLower.sig_lower
#print axioms LibASigLower.not_perfect_lower
#print axioms LibASigLower.no_357s

#print axioms LibASigLower.le_of_add_eq
#print axioms LibASigLower.even_pos
