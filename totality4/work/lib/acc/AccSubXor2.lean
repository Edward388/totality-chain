/-
  lib/acc/AccSubXor2.lean — T46 shared library, P vs NP cell 5' (round 539). Subset XOR over inputs 0..k-1:
  a function that ignores some input i < k has subset XOR false (subX_zero); a 0/1-weight MOD_3 gate whose count
  is the count of inputs 0..d-1 plus a part fixed by the outer inputs has subset XOR (it d t).a (gate_sup).
    upd_off, subX_shift, xor_self', subX_zero, rotN, ev_shift, gate_sup
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubXor
namespace LibAccSubXor2
set_option autoImplicit false
open LibAccDelta3 (T3 it)
open LibAccSubXor (ev upd subX cntB subX_congr subx_cnt sub_ev bself bne)

theorem upd_off (x x' : Nat → Bool) (i k : Nat) (v : Bool) (h : ∀ j, j ≠ i → x j = x' j) :
    ∀ j, j ≠ i → upd x k v j = upd x' k v j := by
  intro j hj
  show cond (Nat.beq j k) v (x j) = cond (Nat.beq j k) v (x' j)
  rw [h j hj]

theorem subX_shift (f : (Nat → Bool) → Bool) (i : Nat)
    (hf : ∀ y y' : Nat → Bool, (∀ j, j ≠ i → y j = y' j) → f y = f y') :
    ∀ k, k ≤ i → ∀ x x' : Nat → Bool, (∀ j, j ≠ i → x j = x' j) → subX k f x = subX k f x'
  | 0, _, x, x', h => hf x x' h
  | k + 1, hk, x, x', h => by
    show xor (subX k f (upd x k false)) (subX k f (upd x k true)) = xor (subX k f (upd x' k false)) (subX k f (upd x' k true))
    rw [subX_shift f i hf k (Nat.le_of_succ_le hk) (upd x k false) (upd x' k false) (upd_off x x' i k false h),
      subX_shift f i hf k (Nat.le_of_succ_le hk) (upd x k true) (upd x' k true) (upd_off x x' i k true h)]

theorem xor_self' (b : Bool) : xor b b = false := by cases b <;> rfl

/-- **A function ignoring input i < k has subset XOR false.** -/
theorem subX_zero (f : (Nat → Bool) → Bool) (i : Nat)
    (hf : ∀ y y' : Nat → Bool, (∀ j, j ≠ i → y j = y' j) → f y = f y') :
    ∀ k, i < k → ∀ x : Nat → Bool, subX k f x = false
  | 0, h, _ => absurd h (Nat.not_lt_zero i)
  | k + 1, h, x => by
    show xor (subX k f (upd x k false)) (subX k f (upd x k true)) = false
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e =>
      have q : subX k f (upd x k false) = subX k f (upd x k true) :=
        subX_shift f i hf k (Nat.le_of_eq e.symm) _ _ (fun j hj => by
          show cond (Nat.beq j k) false (x j) = cond (Nat.beq j k) true (x j)
          rw [bne j k (fun q => hj (q.trans e.symm))]; rfl)
      rw [q]; exact xor_self' _
    | .inr l =>
      rw [subX_zero f i hf k l (upd x k false), subX_zero f i hf k l (upd x k true)]; rfl

def rotN : Nat → T3 → T3
  | 0, t => t
  | c + 1, t => rotN c (LibAccSubXor.rot t)

theorem ev_shift : ∀ (c : Nat) (t : T3) (w : Nat), ev t (c + w) = ev (rotN c t) w
  | 0, t, w => by rw [Nat.zero_add]; rfl
  | c + 1, t, w => by
    rw [Nat.add_right_comm c 1 w]
    show ev (LibAccSubXor.rot t) (c + w) = ev (rotN c (LibAccSubXor.rot t)) w
    exact ev_shift c (LibAccSubXor.rot t) w

/-- **A gate counting inputs 0..d-1 plus a part c fixed by the outer inputs has subset XOR (it d (rotN c t)).a.** -/
theorem gate_sup (t : T3) (d : Nat) (x : Nat → Bool) (E : (Nat → Bool) → Nat)
    (hE : ∀ y : Nat → Bool, (∀ j, d ≤ j → y j = x j) → E y = E x) :
    subX d (fun y => ev t (E y + cntB y d)) x = (it d (rotN (E x) t)).a := by
  rw [← sub_ev]
  refine Eq.trans (subX_congr d _ (fun y => ev t (E x + cntB y d)) x (fun y hy => by rw [hE y hy])) ?_
  rw [subx_cnt]
  exact LibAccSubXor.sub_congr' d _ _ (fun w => ev_shift (E x) t w)

end LibAccSubXor2

#print axioms LibAccSubXor2.upd_off
#print axioms LibAccSubXor2.subX_shift
#print axioms LibAccSubXor2.xor_self'
#print axioms LibAccSubXor2.subX_zero
#print axioms LibAccSubXor2.ev_shift
#print axioms LibAccSubXor2.gate_sup
