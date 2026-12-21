/-
  lib/acc/AccEwAF3.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2: the union bound for the AF
  approximation. With masks of length K at least every OR/AND fan-in and t rounds, at every input y the rounds τ on
  which some gate fails number at most (#OR/AND gates) · (2^K)^t / 2^t.
    lenL, len_vals        fan-in and the length of the value vector
    gcA, gcL, gc_le_sz    number of OR/AND gates, at most the size szA
    FanK, FanKL           every OR/AND gate has fan-in ≤ K
    gate_cnt              2^t · #{τ : one gate fails} ≤ (2^K)^t
    bad_cnt               FanK K f ⇒ 2^t · #{τ : badA τ y f} ≤ gcA f · (2^K)^t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAF2

namespace LibAccEwAF3
open Found.Pnp815 LibAccSmallBias LibAccFqRounds LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwParity LibAccEwOrT
  LibAccEwAF1 LibAccEwAF2 LibAccEwMulti

def lenL : AFL → Nat
  | .nil => 0
  | .cons _ l => lenL l + 1

theorem len_vals (x : Nat → Bool) : ∀ l : AFL, (valsL x l).length = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_vals x l)

theorem len_neg : ∀ v : List Bool, (negV v).length = v.length
  | [] => rfl
  | _ :: v => congrArg (· + 1) (len_neg v)

mutual
def gcA : AF → Nat
  | .var _ => 0
  | .neg f => gcA f
  | .andG l => gcL l + 1
  | .orG l => gcL l + 1
  | .modG _ l => gcL l
def gcL : AFL → Nat
  | .nil => 0
  | .cons f l => gcA f + gcL l
end

mutual
theorem gc_le_sz : ∀ f : AF, gcA f ≤ szA f
  | .var _ => Nat.le_refl 0
  | .neg f => Nat.le_trans (gc_le_sz f) (Nat.le_succ _)
  | .andG l => Nat.succ_le_succ (gcL_le_sz l)
  | .orG l => Nat.succ_le_succ (gcL_le_sz l)
  | .modG _ l => Nat.le_trans (gcL_le_sz l) (Nat.le_succ _)
theorem gcL_le_sz : ∀ l : AFL, gcL l ≤ szL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (gc_le_sz f) (gcL_le_sz l)
end

mutual
def FanK (K : Nat) : AF → Prop
  | .var _ => True
  | .neg f => FanK K f
  | .andG l => lenL l ≤ K ∧ FanKL K l
  | .orG l => lenL l ≤ K ∧ FanKL K l
  | .modG _ l => FanKL K l
def FanKL (K : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => FanK K f ∧ FanKL K l
end

theorem sum0 {X : Type} : ∀ l : List X, sumS (fun _ => (0 : Nat)) l = 0
  | [] => rfl
  | _ :: l => by show 0 + _ = 0; rw [sum0 l]

/-- **One gate.** -/
theorem gate_cnt (K t : Nat) (v : List Bool) (hv : v.length ≤ K) :
    2 ^ t * sumS (fun τ => LibAccMultilin.bv (gfail τ v)) (tupL (cube K) t) ≤ (2 ^ K) ^ t := by
  cases ho : orL v with
  | false =>
    have e : sumS (fun τ => LibAccMultilin.bv (gfail τ v)) (tupL (cube K) t) = 0 := by
      show sumS (fun τ => LibAccMultilin.bv (orL v && failR v τ)) _ = 0
      rw [ho]; exact sum0 _
    rw [e, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    have e : sumS (fun τ => LibAccMultilin.bv (gfail τ v)) (tupL (cube K) t) =
        sumS (fun τ => LibAccMultilin.bv (failR v τ)) (tupL (cube K) t) := by
      show sumS (fun τ => LibAccMultilin.bv (orL v && failR v τ)) _ = _
      rw [ho]; rfl
    rw [e]; exact Nat.le_of_eq (or_fail_K v ho K t hv)

theorem comb (t A B G N : Nat) (h1 : 2 ^ t * A ≤ G * N) (h2 : 2 ^ t * B ≤ N) (S : Nat) (hS : S ≤ A + B) :
    2 ^ t * S ≤ (G + 1) * N := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ hS) ?_
  have e : 2 ^ t * (A + B) = 2 ^ t * A + 2 ^ t * B := by generalize 2 ^ t = P; lib_nat
  rw [e]
  refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
  lib_nat

theorem comb2 (t A B GA GB N : Nat) (h1 : 2 ^ t * A ≤ GA * N) (h2 : 2 ^ t * B ≤ GB * N) (S : Nat) (hS : S ≤ A + B) :
    2 ^ t * S ≤ (GA + GB) * N := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ hS) ?_
  have e : 2 ^ t * (A + B) = 2 ^ t * A + 2 ^ t * B := by generalize 2 ^ t = P; lib_nat
  rw [e]
  refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
  lib_nat

mutual
/-- **Union bound over the gates.** -/
theorem bad_cnt (K t : Nat) (y : List Bool) : ∀ f : AF, FanK K f →
    2 ^ t * sumS (fun τ => LibAccMultilin.bv (badA τ y f)) (tupL (cube K) t) ≤ gcA f * (2 ^ K) ^ t
  | .var _, _ => by
    show 2 ^ t * sumS (fun _ => (0 : Nat)) (tupL (cube K) t) ≤ 0 * _
    rw [sum0, Nat.mul_zero]; exact Nat.zero_le _
  | .neg f, hK => bad_cnt K t y f hK
  | .andG l, ⟨hl, hK⟩ => comb t _ _ _ _ (badL_cnt K t y l hK)
      (gate_cnt K t _ (by rw [len_neg, len_vals]; exact hl)) _ (sumS_le_add _ _ _ (fun τ => bv_or _ _) _)
  | .orG l, ⟨hl, hK⟩ => comb t _ _ _ _ (badL_cnt K t y l hK)
      (gate_cnt K t _ (by rw [len_vals]; exact hl)) _ (sumS_le_add _ _ _ (fun τ => bv_or _ _) _)
  | .modG _ l, hK => badL_cnt K t y l hK
theorem badL_cnt (K t : Nat) (y : List Bool) : ∀ l : AFL, FanKL K l →
    2 ^ t * sumS (fun τ => LibAccMultilin.bv (badL τ y l)) (tupL (cube K) t) ≤ gcL l * (2 ^ K) ^ t
  | .nil, _ => by
    show 2 ^ t * sumS (fun _ => (0 : Nat)) (tupL (cube K) t) ≤ 0 * _
    rw [sum0, Nat.mul_zero]; exact Nat.zero_le _
  | .cons f l, ⟨hf, hl⟩ => comb2 t _ _ _ _ _ (bad_cnt K t y f hf) (badL_cnt K t y l hl) _
      (sumS_le_add _ _ _ (fun τ => bv_or _ _) _)
end

end LibAccEwAF3

#print axioms LibAccEwAF3.len_vals
#print axioms LibAccEwAF3.len_neg
#print axioms LibAccEwAF3.gc_le_sz
#print axioms LibAccEwAF3.gcL_le_sz
#print axioms LibAccEwAF3.sum0
#print axioms LibAccEwAF3.gate_cnt
#print axioms LibAccEwAF3.comb
#print axioms LibAccEwAF3.comb2
#print axioms LibAccEwAF3.bad_cnt
#print axioms LibAccEwAF3.badL_cnt
