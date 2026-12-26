/-
  lib/acc/AccPairOff.lean — T46 shared library, P vs NP cell 5' (round 1081, mixed solutions with a nonzero F_2 target).
  Join 2M paired inputs with E extra bits s (catP, blt_t, blt_f, sub_add', cat_lo, cat_hi): a form on the joined point
  is the pair part plus the extra part (lin_agree, lin_cat; sw_agree, sw_cat). So with s chosen for the F_2 targets,
  Yu's paired solution for the shifted F_3 right-hand side solves every F_3 equation, and every pair-constant F_2 weight
  takes the parity of its extra part (pair_sol_off).
    catP (definition); blt_t, blt_f, sub_add', cat_lo, cat_hi, lin_agree, lin_cat, sw_agree, sw_cat, pair_sol_off
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairSol
namespace LibAccPairOff
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)
open LibAccALMSol (linEv)
open LibAccEch2 (Indep)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccYuSol (nthF)
open LibAccMod2Affine (sw)
open LibAccPairSol (dbl pairF pair_sol md2_dbl sw_dbl lin_congr)

/-- pairs below 2M, then the extra bits s. -/
def catP (M : Nat) (q s : Nat → Bool) (i : Nat) : Bool := cond (Nat.blt i (2 * M)) (dbl q i) (s (i - 2 * M))

theorem blt_t : ∀ a b : Nat, a < b → Nat.blt a b = true
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => blt_t a b (Nat.lt_of_succ_lt_succ h)

theorem blt_f : ∀ a b : Nat, b ≤ a → Nat.blt a b = false
  | _, 0, _ => by cases ‹Nat› <;> rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => blt_f a b (Nat.le_of_succ_le_succ h)

theorem sub_add' (a b : Nat) : a + b - a = b := by
  induction a with
  | zero => exact Nat.zero_add b
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem cat_lo (M : Nat) (q s : Nat → Bool) (i : Nat) (h : i < 2 * M) : catP M q s i = dbl q i := by
  unfold catP; rw [blt_t i (2 * M) h]; rfl

theorem cat_hi (M : Nat) (q s : Nat → Bool) (e : Nat) : catP M q s (2 * M + e) = s e := by
  unfold catP; rw [blt_f (2 * M + e) (2 * M) (Nat.le_add_right _ _), sub_add']; rfl

theorem lin_agree {R : Type} (K : CRing R) (c : Nat → R) (p p' : Nat → Bool) :
    ∀ n, (∀ i, i < n → p i = p' i) → linEv K c p n = linEv K c p' n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (linEv K c p n) (cond (p n) (c n) K.zero) = K.add (linEv K c p' n) (cond (p' n) (c n) K.zero)
    rw [lin_agree K c p p' n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- **A form on the joined point splits into the pair part and the extra part.** -/
theorem lin_cat {R : Type} (K : CRing R) (c : Nat → R) (M : Nat) (q s : Nat → Bool) :
    ∀ E, linEv K c (catP M q s) (2 * M + E) = K.add (linEv K c (dbl q) (2 * M)) (linEv K (fun e => c (2 * M + e)) s E)
  | 0 => by
    show linEv K c (catP M q s) (2 * M) = K.add _ K.zero
    rw [LibAccPairSol.add_zero_r K]
    exact lin_agree K c _ _ (2 * M) (fun i hi => cat_lo M q s i hi)
  | E + 1 => by
    show K.add (linEv K c (catP M q s) (2 * M + E)) (cond (catP M q s (2 * M + E)) (c (2 * M + E)) K.zero) =
      K.add (linEv K c (dbl q) (2 * M)) (K.add (linEv K (fun e => c (2 * M + e)) s E) (cond (s E) (c (2 * M + E)) K.zero))
    rw [lin_cat K c M q s E, cat_hi, K.add_assoc]

theorem sw_agree (f : Nat → Nat) (p p' : Nat → Bool) : ∀ n, (∀ i, i < n → p i = p' i) → sw f p n = sw f p' n
  | 0, _ => rfl
  | n + 1, h => by
    show sw f p n + cond (p n) (f n) 0 = sw f p' n + cond (p' n) (f n) 0
    rw [sw_agree f p p' n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sw_cat (f : Nat → Nat) (M : Nat) (q s : Nat → Bool) :
    ∀ E, sw f (catP M q s) (2 * M + E) = sw f (dbl q) (2 * M) + sw (fun e => f (2 * M + e)) s E
  | 0 => sw_agree f _ _ (2 * M) (fun i hi => cat_lo M q s i hi)
  | E + 1 => by
    show sw f (catP M q s) (2 * M + E) + cond (catP M q s (2 * M + E)) (f (2 * M + E)) 0 =
      sw f (dbl q) (2 * M) + (sw (fun e => f (2 * M + e)) s E + cond (s E) (f (2 * M + E)) 0)
    rw [sw_cat f M q s E, cat_hi, Nat.add_assoc]

/-- **Mixed solution with extra bits.** Fix extra bits s after the 2M paired inputs (chosen to meet the F_2 targets).
    If the pair-summed F_3 forms are independent and satisfy Yu's condition, some paired choice q solves every F_3
    equation on the joined point, and every pair-constant F_2 weight has the parity of its extra part. -/
theorem pair_sol_off (M m E : Nat) (V : List (Nat → ZN 2)) (c : Nat → Nat → ZN 2)
    (hV : ∀ j k, nthF (znR 2) V j k = pairF (znR 2) (c j) k)
    (hl : V.length = m + 1) (hi : Indep (znR 2) M V) (hm : MS fld3 M (fun i => 4 * i - 2) V) (b : Nat → ZN 2)
    (s : Nat → Bool) :
    ∃ q : Nat → Bool, (∀ j, j < m + 1 → linEv (znR 2) (c j) (catP M q s) (2 * M + E) = b j) ∧
      (∀ f : Nat → Nat, (∀ k, f (2 * k) = f (2 * k + 1)) →
        md 2 (sw f (catP M q s) (2 * M + E)) = md 2 (sw (fun e => f (2 * M + e)) s E)) := by
  let K := znR 2
  let b' : Nat → ZN 2 := fun j => K.add (b j) (K.neg (linEv K (fun e => c j (2 * M + e)) s E))
  match pair_sol M m V c hV hl hi hm b' with
  | ⟨q, hq⟩ =>
    refine ⟨q, fun j hj => ?_, fun f hf => ?_⟩
    · rw [lin_cat, hq j hj]
      show K.add (K.add (b j) (K.neg _)) _ = b j
      rw [K.add_assoc, K.add_comm (K.neg _), K.add_neg, LibAccPairSol.add_zero_r K]
    · rw [sw_cat, LibMod.md_add (by decide : 0 < 2), md2_dbl f hf q M, Nat.zero_add, LibMod.md_md (by decide : 0 < 2)]

end LibAccPairOff

#print axioms LibAccPairOff.blt_t
#print axioms LibAccPairOff.blt_f
#print axioms LibAccPairOff.sub_add'
#print axioms LibAccPairOff.cat_lo
#print axioms LibAccPairOff.cat_hi
#print axioms LibAccPairOff.lin_agree
#print axioms LibAccPairOff.lin_cat
#print axioms LibAccPairOff.sw_agree
#print axioms LibAccPairOff.sw_cat
#print axioms LibAccPairOff.pair_sol_off
