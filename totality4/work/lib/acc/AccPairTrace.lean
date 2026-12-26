/-
  lib/acc/AccPairTrace.lean — T46 shared library, P vs NP cell 5' (round 846). **The trace of the gates containing a
  pair, and cutting gates.** For a MOD_2-of-MOD_6 circuit with weights in {0, 1, 2, 4, 5} (zero on gates g >= r)
  computing the second count bit, and a pair i != j below n contained (with nonzero weights) in t gates: every
  repetition-free list of other positions that have nonzero weight in all t gates has length at most 3 + 2 * 6^t
  (pair_trace; columns = base-6 codes of the weights on those t gates). So any longer list of positions below n
  contains a position e and a gate g < r containing the pair with weight 0 at e (cut_exists, found by a finite
  search, no excluded middle). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairCover
namespace LibAccPairTrace
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccZsList (len app)
open LibAccNatListCnt (cnt allG)
open LibAccB2PairCap (cp inU allG_of)
open LibAccB2PairCapM (b2_pair_capM q_bound)
open LibAccGateList (upto upto_mem mem_upto codeL codeL_lt codeL_inj)
open LibAccSigFiber (w_lt6)

/-- **Trace bound for the gates containing a pair.** -/
theorem pair_trace (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1) :
    len l ≤ 3 + 2 * 6 ^ len (upto (cp a i j) r) := by
  let T := upto (cp a i j) r
  let col : Nat → Nat := fun e => codeL 6 (fun g => a g e) T
  have inT : ∀ g, cp a i j g = true → g ∈ T := fun g hc => by
    match Nat.lt_or_ge g r with
    | Or.inl hg => exact mem_upto _ r g hc hg
    | Or.inr hg =>
      have hz := LibAccB2PairCap.nz_pair_i a i j g hc
      rw [ha0 g i hg] at hz; exact Bool.noConfusion hz
  have hcolA : ∀ e e', col e = col e' → ∀ g, cp a i j g = true → a g e = a g e' :=
    fun e e' he g hc => codeL_inj 6 _ _ T (fun g _ => w_lt6 a hw g e) (fun g _ => w_lt6 a hw g e') he g (inT g hc)
  obtain ⟨bs, Q, hQ, hlen, hbs⟩ := b2_pair_capM n r h a hw hC i j hij hi hj col hcolA l hlU hpl
  have hQb := q_bound col (6 ^ len T) Q (fun e _ => codeL_lt 6 _ T (fun g _ => w_lt6 a hw g e)) hQ
  rw [hlen]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 3 hbs) (Nat.le_refl 3)) hQb

theorem allG_false (P : Nat → Bool) : ∀ r, allG r P = false → ∃ g, g < r ∧ P g = false
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    have h' : (allG r P && P r) = false := h
    cases hp : P r
    · exact ⟨r, Nat.lt_succ_self r, hp⟩
    · rw [hp] at h'
      cases ha : allG r P
      · obtain ⟨g, hg, hpg⟩ := allG_false P r ha
        exact ⟨g, Nat.lt_succ_of_lt hg, hpg⟩
      · rw [ha] at h'; exact Bool.noConfusion h'

theorem find_false (f : Nat → Bool) : ∀ l : List Nat, (∀ e, e ∈ l → f e = true) ∨ (∃ e, e ∈ l ∧ f e = false)
  | [] => Or.inl (fun _ he => by cases he)
  | x :: l => by
    cases hx : f x
    · exact Or.inr ⟨x, List.Mem.head _, hx⟩
    · cases find_false f l with
      | inl h => exact Or.inl (fun e he => by
          cases he with
          | head => exact hx
          | tail _ he' => exact h e he')
      | inr h =>
        obtain ⟨e, he, hfe⟩ := h
        exact Or.inr ⟨e, List.Mem.tail _ he, hfe⟩

/-- **A long list forces a cutting gate.** -/
theorem cut_exists (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (l : List Nat) (hln : ∀ e, e ∈ l → e < n) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1)
    (hlong : 3 + 2 * 6 ^ len (upto (cp a i j) r) < len l) :
    ∃ e g, e ∈ l ∧ g < r ∧ cp a i j g = true ∧ a g e = 0 := by
  cases find_false (inU a i j n r) l with
  | inl hU =>
    exact absurd (Nat.lt_of_le_of_lt (pair_trace n r h a hw ha0 hC i j hij hi hj l hU hpl) hlong) (Nat.lt_irrefl _)
  | inr hx =>
    obtain ⟨e, he, hf⟩ := hx
    have hf' : (Nat.blt e n && allG r (fun g => !cp a i j g || !Nat.beq (a g e) 0)) = false := hf
    have hb : Nat.blt e n = true := Nat.ble_eq_true_of_le (hln e he)
    rw [hb] at hf'
    obtain ⟨g, hg, hpg⟩ := allG_false _ r hf'
    refine ⟨e, g, he, hg, ?_⟩
    revert hpg
    cases hc : cp a i j g
    · intro q; exact Bool.noConfusion q
    · cases hz : Nat.beq (a g e) 0
      · intro q; exact Bool.noConfusion q
      · intro _; exact ⟨rfl, LibMod.beq_true hz⟩

end LibAccPairTrace

#print axioms LibAccPairTrace.pair_trace
#print axioms LibAccPairTrace.allG_false
#print axioms LibAccPairTrace.find_false
#print axioms LibAccPairTrace.cut_exists
