/-
  lib/acc/AccTopSum.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case): the top majority
  read from one polynomial under one modulus (Beigel–Tarui Lemma 2.5 + Fact 2.7 at the top, window 5 REQUESTS 13:05 PST).
  Each seed polynomial P_s has bmod m (P_s(v)) equal to its output bit o_s (the single-prime nested reading, see
  AccSeedSum.nest_chain). Amplify every copy by ampI j and add: the single reading bmod (m^(2^j)) of the sum is the
  exact number of outputs 1 once 2 · #Seeds ≤ m^(2^j), so the top threshold majZ gives the majority.
    ampL, MatchB              amplified copies, outputs matched modulo m
    cong_sum                  Σ_s ampN j (P_s(v)) ≡ Σ_s o_s  (mod m^(2^j))
    sumI_le, read_sum         bmod (m^(2^j)) (value of the summed polynomial) = Σ_s o_s
    top_sum                   more than half right  ⇒  majZ S (bmod (m^(2^j)) (evalI (sumP (ampL j Ps)) v)) = f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedSum
import lib.acc.AccMajSum
import lib.acc.AccFoldI

namespace LibAccTopSum
open LibInt LibAccMultilin LibAccEsymB LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccTopMaj LibAccMajSum LibAccFoldI

/-- the amplified copies. -/
def ampL (j : Nat) : List PolI → List PolI
  | [] => []
  | P :: Ps => ampI j P :: ampL j Ps

/-- copies matched to outputs modulo m. -/
def MatchB (m : Nat) (v : Nat → Int) : List PolI → List Bool → Prop
  | [], os => os = []
  | P :: Ps, os => match os with
    | [] => False
    | o :: os => bmod m (evalI P v) = bInt o ∧ MatchB m v Ps os

theorem bInt01 : ∀ o : Bool, bInt o = 0 ∨ bInt o = 1
  | false => Or.inl rfl
  | true => Or.inr rfl

theorem cong_sum {m : Nat} (hm : 0 < m) (j : Nat) (v : Nat → Int) : ∀ Ps os, MatchB m v Ps os →
    CongM (Int.ofNat (sqNat m j)) (evalI (sumP (ampL j Ps)) v) (sumI os)
  | [], [], _ => cong_refl _ _
  | [], o :: os, h => nomatch (show o :: os = [] from h)
  | _ :: _, [], h => False.elim h
  | P :: Ps, o :: os, ⟨h1, h2⟩ => by
    show CongM _ (evalI (ampI j P ++ sumP (ampL j Ps)) v) (bInt o + sumI os)
    rw [evalI_app, evalI_ampI]
    have hc := amp_cong hm j (evalI P v) (by rw [h1]; exact bInt01 o)
    rw [h1] at hc
    exact cong_add hc (cong_sum hm j v Ps os h2)

theorem cntB_le : ∀ l : List Bool, cntB l ≤ lenB l
  | [] => Nat.le_refl 0
  | true :: l => show 1 + cntB l ≤ lenB l + 1 by
      rw [Nat.add_comm]; exact Nat.succ_le_succ (cntB_le l)
  | false :: l => show 0 + cntB l ≤ lenB l + 1 by
      rw [Nat.zero_add]; exact Nat.le_succ_of_le (cntB_le l)

theorem sqNat_pos {m : Nat} (hm : 0 < m) : ∀ j, 0 < sqNat m j
  | 0 => hm
  | j + 1 => Nat.mul_pos (sqNat_pos hm j) (sqNat_pos hm j)

/-- **One reading of the sum.** -/
theorem read_sum {m : Nat} (hm : 0 < m) (j : Nat) (v : Nat → Int) (Ps : List PolI) (os : List Bool)
    (hb : MatchB m v Ps os) (hS : 2 * lenB os ≤ sqNat m j) :
    bmod (sqNat m j) (evalI (sumP (ampL j Ps)) v) = sumI os := by
  match cong_sum hm j v Ps os hb with
  | ⟨t, ht⟩ =>
    rw [ht, bmod_add_mul (sqNat_pos hm j), sumI_cnt]
    exact bmod_ofNat (sqNat_pos hm j) (Nat.le_trans (Nat.mul_le_mul_left 2 (cntB_le os)) hS)

/-- **Top majority under one modulus.** -/
theorem top_sum {m : Nat} (hm : 0 < m) (j : Nat) (v : Nat → Int) (Ps : List PolI) (os : List Bool)
    (hb : MatchB m v Ps os) (hS : 2 * lenB os ≤ sqNat m j) (f : Bool) (h : lenB os < 2 * agree f os) :
    majZ (lenB os) (bmod (sqNat m j) (evalI (sumP (ampL j Ps)) v)) = f := by
  rw [read_sum hm j v Ps os hb hS]; exact maj_correct f os h

end LibAccTopSum

#print axioms LibAccTopSum.bInt01
#print axioms LibAccTopSum.cong_sum
#print axioms LibAccTopSum.cntB_le
#print axioms LibAccTopSum.sqNat_pos
#print axioms LibAccTopSum.read_sum
#print axioms LibAccTopSum.top_sum
