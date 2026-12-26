/-
  lib/acc/AccSigCount.lean — T46 shared library, P vs NP cell 5' (round 834). **Signature count for the second count
  bit.** For a MOD_2-of-MOD_6 circuit with weights in {0, 1, 2, 4, 5} (zero on gates g >= r) computing the second count
  bit, every input x below n with signature size m = |{g < r : a g x != 0}| satisfies n <= (4 + 2 * 6^m) * 2^m + 1
  (sig_count): the other n - 1 positions split into at most 2^m fibers of the zero/nonzero code (AccSigFiber.fiber_bound).
  Helpers: cnt_upto (lists of gates have no repetitions), len_excl (n - 1 positions other than x). Lean 4 core only,
  proofs by hand, no axioms.
-/
import lib.acc.AccSigFiber
namespace LibAccSigCount
set_option autoImplicit false
open LibMod (md beq_self)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccZsList (len lsum app lsum_app len_app)
open LibAccTripSplit (ic)
open LibAccNatListCnt (cnt)
open LibAccB2PairCapM (sumC sumC_le lsum_sumC)
open LibAccGateList (upto upto_mem codeL_lt cnt_filt)
open LibAccSigFiber (sig tcode fiber_bound)

theorem bne_of_ne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => bne_of_ne a b (fun e => h (congrArg Nat.succ e))

theorem cnt_app (q : Nat) (A B : List Nat) : cnt q (app A B) = cnt q A + cnt q B := lsum_app _ 0 A B

theorem cnt_upto (P : Nat → Bool) : ∀ r q, cnt q (upto P r) ≤ 1 ∧ (P q = false → cnt q (upto P r) = 0) ∧
    (r ≤ q → cnt q (upto P r) = 0)
  | 0, _ => ⟨Nat.zero_le 1, fun _ => rfl, fun _ => rfl⟩
  | r + 1, q => by
    have ih := cnt_upto P r q
    show cnt q (app (upto P r) (cond (P r) [r] [])) ≤ 1 ∧ (P q = false → cnt q (app (upto P r) (cond (P r) [r] [])) = 0) ∧
      (r + 1 ≤ q → cnt q (app (upto P r) (cond (P r) [r] [])) = 0)
    rw [cnt_app]
    match Nat.decEq r q with
    | isTrue e =>
      rw [ih.2.2 (Nat.le_of_eq e), Nat.zero_add, ← e]
      refine ⟨?_, ?_, fun h => absurd h (Nat.not_succ_le_self r)⟩
      · cases P r
        · exact Nat.zero_le 1
        · show cond (Nat.beq r r) 1 0 + 0 ≤ 1
          rw [beq_self]; exact Nat.le_refl 1
      · intro hp; rw [hp]; rfl
    | isFalse ne =>
      have h0 : cnt q (cond (P r) [r] []) = 0 := by
        cases P r
        · rfl
        · show cond (Nat.beq r q) 1 0 + 0 = 0
          rw [bne_of_ne r q ne]; rfl
      rw [h0, Nat.add_zero]
      exact ⟨ih.1, ih.2.1, fun h => ih.2.2 (Nat.le_of_succ_le h)⟩

def excl (x : Nat) : Nat → Bool := fun y => !Nat.beq y x

theorem len_excl (x : Nat) : ∀ r, (r ≤ x → len (upto (excl x) r) = r) ∧ (x < r → len (upto (excl x) r) + 1 = r)
  | 0 => ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero x)⟩
  | r + 1 => by
    have ih := len_excl x r
    show (r + 1 ≤ x → len (app (upto (excl x) r) (cond (excl x r) [r] [])) = r + 1) ∧
      (x < r + 1 → len (app (upto (excl x) r) (cond (excl x r) [r] [])) + 1 = r + 1)
    rw [len_app]
    match Nat.decEq r x with
    | isTrue e =>
      have hp : excl x r = false := by show (!Nat.beq r x) = false; rw [e, beq_self]; rfl
      rw [hp]
      refine ⟨fun h => absurd (e ▸ h) (Nat.not_succ_le_self r), fun _ => ?_⟩
      show len (upto (excl x) r) + 0 + 1 = r + 1
      rw [ih.1 (Nat.le_of_eq e)]
    | isFalse ne =>
      have hp : excl x r = true := by show (!Nat.beq r x) = true; rw [bne_of_ne r x ne]; rfl
      rw [hp]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show len (upto (excl x) r) + 1 = r + 1
        rw [ih.1 (Nat.le_of_succ_le h)]
      · show len (upto (excl x) r) + 1 + 1 = r + 1
        have hxr : x < r := match Nat.lt_or_ge x r with
          | Or.inl l => l
          | Or.inr g => absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) g).symm ne
        rw [ih.2 hxr]

theorem tcode_lt (a : Nat → Nat → Nat) (r x y : Nat) : tcode a r x y < 2 ^ len (sig a r x) :=
  codeL_lt 2 _ (sig a r x) (fun g _ => LibAccSigFiber.ind_lt2 a y g)

/-- **Signature count:** n <= (4 + 2 * 6^m) * 2^m + 1 for every input x. -/
theorem sig_count (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (x : Nat) (hx : x < n) :
    n ≤ (4 + 2 * 6 ^ len (sig a r x)) * 2 ^ len (sig a r x) + 1 := by
  let Ys := upto (excl x) n
  have hYs : ∀ y, y ∈ Ys → y < n ∧ y ≠ x := fun y hy => by
    have hm := upto_mem (excl x) n y hy
    refine ⟨hm.2, fun e => ?_⟩
    have q : (!Nat.beq y x) = true := hm.1
    rw [e, beq_self] at q; exact Bool.noConfusion q
  have hnd : ∀ q, cnt q (x :: Ys) ≤ 1 := fun q => by
    show cond (Nat.beq x q) 1 0 + cnt q Ys ≤ 1
    cases hb : Nat.beq x q
    · exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (cnt_upto (excl x) n q).1
    · have e := LibMod.beq_true hb
      have hpq : excl x q = false := by show (!Nat.beq q x) = false; rw [← e, beq_self]; rfl
      show 1 + cnt q Ys ≤ 1
      rw [(cnt_upto (excl x) n q).2.1 hpq]; exact Nat.le_refl 1
  have hlen : len Ys + 1 = n := (len_excl x n).2 hx
  have hs := lsum_sumC (tcode a r x) (2 ^ len (sig a r x)) Ys (fun y _ => tcode_lt a r x y)
  have hb : ∀ v, lsum (ic (tcode a r x) v) 0 Ys ≤ 4 + 2 * 6 ^ len (sig a r x) := fun v => by
    rw [cnt_filt]
    exact fiber_bound n r h a hw ha0 hC x hx Ys hYs hnd v
  have hle := sumC_le _ _ hb (2 ^ len (sig a r x))
  rw [← hs] at hle
  rw [← hlen]
  exact Nat.add_le_add_right hle 1

end LibAccSigCount

#print axioms LibAccSigCount.bne_of_ne
#print axioms LibAccSigCount.cnt_app
#print axioms LibAccSigCount.cnt_upto
#print axioms LibAccSigCount.excl
#print axioms LibAccSigCount.len_excl
#print axioms LibAccSigCount.tcode_lt
#print axioms LibAccSigCount.sig_count
