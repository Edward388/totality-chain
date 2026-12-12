/-
  lib/SConvSubseq.lean — T46 shared library: subsequences, shifts and the Cauchy property of convergent sequences
  in a closeness space (MetricTop.ESp).
    StrictInc φ             φ n < φ (n + 1) for all n
    le_of_strictInc         n ≤ φ n
    sconv_subseq            x_n → L ⇒ x_{φ n} → L
    sconv_shift             x_n → L ⇒ x_{n + k} → L
    sconv_unshift           x_{n + k} → L ⇒ x_n → L
    SCauchy, sconv_scauchy  a convergent sequence is Cauchy: near e (x m) (x n) for m, n ≥ N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SeqCont

namespace LibSConvSubseq
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type} (S : ESp K P α)

def StrictInc (φ : Nat → Nat) : Prop := ∀ n, φ n < φ (n + 1)

theorem le_of_strictInc {φ : Nat → Nat} (h : StrictInc φ) : ∀ n, n ≤ φ n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (le_of_strictInc h n) (h n))

/-- **Subsequences of convergent sequences converge to the same limit.** -/
theorem sconv_subseq {x : Nat → α} {L : α} {φ : Nat → Nat} (hφ : StrictInc φ) (hx : SConv K P S x L) :
    SConv K P S (fun n => x (φ n)) L := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  exact ⟨N, fun n hn => hN (φ n) (Nat.le_trans hn (le_of_strictInc hφ n))⟩

theorem sconv_shift {x : Nat → α} {L : α} (k : Nat) (hx : SConv K P S x L) :
    SConv K P S (fun n => x (n + k)) L := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  exact ⟨N, fun n hn => hN (n + k) (Nat.le_trans hn (Nat.le_add_right n k))⟩

theorem sconv_unshift {x : Nat → α} {L : α} (k : Nat) (hx : SConv K P S (fun n => x (n + k)) L) :
    SConv K P S x L := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  refine ⟨N + k, fun n hn => ?_⟩
  obtain ⟨j, hj⟩ := Nat.le.dest hn
  have h : S.near e (x (N + j + k)) L := hN (N + j) (Nat.le_add_right N j)
  have q : N + j + k = n := by rw [← hj]; lib_nat
  rw [q] at h
  exact h

/-- Cauchy sequences in a closeness space. -/
def SCauchy (x : Nat → α) : Prop := ∀ e, PosE K P e → ∃ N, ∀ m n, N ≤ m → N ≤ n → S.near e (x m) (x n)

include F in
/-- **A convergent sequence is Cauchy.** -/
theorem sconv_scauchy {x : Nat → α} {L : α} (hx : SConv K P S x L) : SCauchy K P S x := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := hx _ hh
  refine ⟨N, fun m n hm hn => ?_⟩
  have t := S.tri _ _ _ _ _ (hN m hm) (S.symm _ _ _ (hN n hn))
  rw [half_add K P F he] at t
  exact t

end LibSConvSubseq

#print axioms LibSConvSubseq.le_of_strictInc
#print axioms LibSConvSubseq.sconv_subseq
#print axioms LibSConvSubseq.sconv_shift
#print axioms LibSConvSubseq.sconv_unshift
#print axioms LibSConvSubseq.sconv_scauchy
