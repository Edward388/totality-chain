/-
  lib/acc/AccIdxFill.lean — T46 shared library, P vs NP cell 5' (round 1070, free variable-index literals).
  For a dense Sigma_3-SAT template whose free bits sit in the variable-index field of literals: the value vb of a
  little-endian bit list (bv1, vb) is inverted by binT (bin_vb) and is below 2^length (vb_lt); the W input bits from
  position j0 (blk, frees, len_blk, fill_frees) have value 0 exactly when all are false (vb_zero, vb_pos); and filling
  the template literal tLitF gives the encoded literal with index vb(blk) (fill_litF).
    bv1, vb, blk, frees, tLitF (definitions); bv1_lt, bin_vb, vb_lt, len_blk, fill_frees, vb_zero, vb_pos, fill_litF
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Bin
namespace LibAccIdxFill
set_option autoImplicit false
open LibMod
open LibAccHadAgree (binT bitN len_binT)
open LibAccBinCnf (fill fillB cst encLitB fill_cst map_app)

def bv1 (b : Bool) : Nat := cond b 1 0

/-- value of a little-endian bit list. -/
def vb : List Bool → Nat
  | [] => 0
  | b :: l => bv1 b + 2 * vb l

theorem bv1_lt (b : Bool) : bv1 b < 2 := by cases b <;> decide

/-- **binT inverts vb.** -/
theorem bin_vb : ∀ l : List Bool, binT l.length (vb l) = l
  | [] => rfl
  | b :: l => by
    have u := md_unique (n := 2) (bv1_lt b) (show bv1 b + 2 * vb l = 2 * vb l + bv1 b by lib_nat)
    show bitN (md 2 (bv1 b + 2 * vb l)) :: binT l.length (dv 2 (bv1 b + 2 * vb l)) = b :: l
    rw [u.1, u.2, bin_vb l]
    cases b <;> rfl

theorem vb_lt : ∀ l : List Bool, vb l < 2 ^ l.length
  | [] => by decide
  | b :: l => by
    have ih := vb_lt l
    show bv1 b + 2 * vb l < 2 ^ (l.length + 1)
    rw [Nat.pow_succ]
    have h1 : bv1 b ≤ 1 := Nat.le_of_lt_succ (bv1_lt b)
    have h2 : 2 * vb l + 2 ≤ 2 ^ l.length * 2 := by
      have e : 2 ^ l.length * 2 = 2 * 2 ^ l.length := Nat.mul_comm _ _
      rw [e]; exact Nat.mul_le_mul_left 2 ih
    have h3 : bv1 b + 2 * vb l < 2 * vb l + 2 := by
      rw [Nat.add_comm]; exact Nat.add_lt_add_left (Nat.lt_succ_of_le h1) _
    exact Nat.lt_of_lt_of_le h3 h2

/-- the W input bits from position j0. -/
def blk (x : Nat → Bool) (j0 : Nat) : Nat → List Bool
  | 0 => []
  | W + 1 => x j0 :: blk x (j0 + 1) W

/-- template positions j0, ..., j0 + W - 1. -/
def frees (j0 : Nat) : Nat → List (Bool ⊕ Nat)
  | 0 => []
  | W + 1 => .inr j0 :: frees (j0 + 1) W

theorem len_blk (x : Nat → Bool) : ∀ W j0, (blk x j0 W).length = W
  | 0, _ => rfl
  | W + 1, j0 => congrArg (· + 1) (len_blk x W (j0 + 1))

theorem fill_frees (x : Nat → Bool) : ∀ W j0, fill x (frees j0 W) = blk x j0 W
  | 0, _ => rfl
  | W + 1, j0 => congrArg (x j0 :: ·) (fill_frees x W (j0 + 1))

/-- a zero value means every bit is false. -/
theorem vb_zero (x : Nat → Bool) : ∀ W j0, vb (blk x j0 W) = 0 → ∀ k, k < W → x (j0 + k) = false
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | W + 1, j0, h, k, hk => by
    have h' : bv1 (x j0) + 2 * vb (blk x (j0 + 1) W) = 0 := h
    have a : bv1 (x j0) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h'))
    have b : 2 * vb (blk x (j0 + 1) W) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h'))
    have b' : vb (blk x (j0 + 1) W) = 0 := by
      cases e : vb (blk x (j0 + 1) W) with
      | zero => rfl
      | succ q => rw [e] at b; exact absurd b (fun z => Nat.noConfusion z)
    cases k with
    | zero =>
      cases e : x j0 with
      | false => rfl
      | true => rw [e] at a; exact absurd a (fun z => Nat.noConfusion z)
    | succ k =>
      have q := vb_zero x W (j0 + 1) b' k (Nat.lt_of_succ_lt_succ hk)
      rw [show j0 + 1 + k = j0 + (k + 1) by lib_nat] at q
      exact q

/-- a true bit makes the value positive. -/
theorem vb_pos (x : Nat → Bool) (W j0 k : Nat) (hk : k < W) (h : x (j0 + k) = true) : vb (blk x j0 W) ≠ 0 :=
  fun z => Bool.noConfusion ((vb_zero x W j0 z k hk).symm.trans h)

/-- template literal (polarity s, tag tg, index = the W input bits from j0). -/
def tLitF (W : Nat) (s : Bool) (tg j0 : Nat) : List (Bool ⊕ Nat) :=
  .inl s :: (cst (binT W tg) ++ frees j0 W)

/-- **Filling a free-index literal.** -/
theorem fill_litF (x : Nat → Bool) (W : Nat) (s : Bool) (tg j0 : Nat) :
    fill x (tLitF W s tg j0) = encLitB W (s, (tg, vb (blk x j0 W))) := by
  show s :: fill x (cst (binT W tg) ++ frees j0 W) = s :: (binT W tg ++ binT W (vb (blk x j0 W)))
  rw [fill, map_app, ← fill, ← fill, fill_cst, fill_frees]
  have e := bin_vb (blk x j0 W)
  rw [len_blk] at e
  rw [e]

end LibAccIdxFill

#print axioms LibAccIdxFill.bv1_lt
#print axioms LibAccIdxFill.bin_vb
#print axioms LibAccIdxFill.vb_lt
#print axioms LibAccIdxFill.len_blk
#print axioms LibAccIdxFill.fill_frees
#print axioms LibAccIdxFill.vb_zero
#print axioms LibAccIdxFill.vb_pos
#print axioms LibAccIdxFill.fill_litF
