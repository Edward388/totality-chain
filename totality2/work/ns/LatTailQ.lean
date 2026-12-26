/-
  ns/LatTailQ.lean — T37 goal G795cnB2-S6b (the tail of the lattice sum over the box, rational form): with the
  weight wH L p = |p|_inf^(-4) for |p|_inf > L and 0 otherwise,
      sum over p in box R of wH L p <= 135 / (L + 1)       uniformly in R             (tail_box)
  from ns/LatTail.lattice_tail on the modes of the box above the shell L (fltG); when L >= R the sum is empty.
    wH, fltG, sum_fltG, lt_of_ble_false, mem_fltG, pw_fltG, fltG_nil, sub_zero_nn, tail_box
  Lean 4 core plus ns/LatTail, ns/TriadSqP. Proofs by hand.
-/
import ns.LatTail
import ns.TriadSqP

namespace LatTailQ
open LibRat LibRing GalerkinQ FlatV NSChain ModeCount CubeCount

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The weight |p|_inf^(-4) above the shell L, zero up to L. -/
def wH (L : Nat) (p : K3) : Q := cond (Nat.ble (nrm p) L) ratR.zero (LatS.w4 p)

/-- The modes with |p|_inf > L. -/
def fltG (L : Nat) : List K3 → List K3
  | [] => []
  | k :: l => cond (Nat.ble (nrm k) L) (fltG L l) (k :: fltG L l)

theorem sum_fltG (L : Nat) : ∀ l : List K3, lsumK (wH L) l = lsumK LatS.w4 (fltG L l)
  | [] => rfl
  | k :: l => by
    show A (wH L k) (lsumK (wH L) l) = lsumK LatS.w4 (cond (Nat.ble (nrm k) L) (fltG L l) (k :: fltG L l))
    rw [sum_fltG L l]
    unfold wH
    cases Nat.ble (nrm k) L with
    | true =>
      show A ratR.zero (lsumK LatS.w4 (fltG L l)) = lsumK LatS.w4 (fltG L l)
      lib_ring
    | false => rfl

theorem lt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl h' => exact h'
  | inr h' =>
    rw [Nat.ble_eq_true_of_le h'] at h
    exact nomatch h

theorem mem_fltG (L : Nat) (x : K3) : ∀ (l : List K3), x ∈ fltG L l → x ∈ l ∧ L < nrm x
  | [], h => nomatch h
  | k :: l, h => by
    have h' : x ∈ cond (Nat.ble (nrm k) L) (fltG L l) (k :: fltG L l) := h
    cases hb : Nat.ble (nrm k) L with
    | true =>
      rw [hb] at h'
      have r := mem_fltG L x l h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      rw [hb] at h'
      cases h' with
      | head => exact ⟨List.Mem.head _, lt_of_ble_false hb⟩
      | tail _ h'' =>
        have r := mem_fltG L x l h''
        exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem pw_fltG (L : Nat) : ∀ (l : List K3), List.Pairwise (fun a b => a ≠ b) l →
    List.Pairwise (fun a b => a ≠ b) (fltG L l)
  | [], _ => List.Pairwise.nil
  | k :: l, hp => by
    cases hp with
    | cons hk hl =>
      show List.Pairwise _ (cond (Nat.ble (nrm k) L) (fltG L l) (k :: fltG L l))
      cases Nat.ble (nrm k) L with
      | true => exact pw_fltG L l hl
      | false => exact List.Pairwise.cons (fun y hy => hk y (mem_fltG L y l hy).1) (pw_fltG L l hl)

theorem fltG_nil (L : Nat) : ∀ l : List K3, (∀ k, k ∈ l → nrm k ≤ L) → fltG L l = []
  | [], _ => rfl
  | k :: l, h => by
    show cond (Nat.ble (nrm k) L) (fltG L l) (k :: fltG L l) = []
    rw [Nat.ble_eq_true_of_le (h k (List.Mem.head _))]
    exact fltG_nil L l (fun x hx => h x (List.Mem.tail _ hx))

theorem sub_zero_nn (X : Q) (h : ratPos.nn X) : ratPos.nn (A X (N ratR.zero)) := PpLip.nn_eq (by lib_ring) h

/-- **The tail of the lattice sum over the box: at most 135 / (L + 1), uniformly in R.** -/
theorem tail_box (R L : Nat) :
    ratPos.nn (A (M (castN ratR 135) (LatticeSum.iv ratR invQ (L + 1))) (N (lsumK (wH L) (box R)))) := by
  rw [sum_fltG]
  cases Nat.lt_or_ge L R with
  | inl h =>
    unfold LatS.w4
    rw [LatS.lsumK_norms (LatticeSum.f4 ratR invQ) (fltG L (box R))]
    exact StretchSq.nn_of_le _ _ (LatTail.lattice_tail ratR RatModel.ratOrd invQ LatS.mul_inv Enst2DBound.one_ne L
      (fltG L (box R)) (pw_fltG L _ (BoxPw.box_pw R)) (fun k hk => (mem_fltG L k _ hk).2) R
      (fun k hk => Nat.le_succ_of_le (LatS.nrm_le R k (BoxGood.box_mem R k (mem_fltG L k _ hk).1))) (Nat.le_of_lt h))
  | inr h =>
    rw [fltG_nil L (box R) (fun k hk => Nat.le_trans (LatS.nrm_le R k (BoxGood.box_mem R k hk)) h)]
    exact sub_zero_nn _ (ratPos.nn_mul _ _ (RatModel.nn_cast ratR RatModel.ratOrd.toCone 135)
      (LatticeSum.iv_nn ratR RatModel.ratOrd invQ LatS.mul_inv Enst2DBound.one_ne L))

end LatTailQ

#print axioms LatTailQ.wH
#print axioms LatTailQ.fltG
#print axioms LatTailQ.sum_fltG
#print axioms LatTailQ.lt_of_ble_false
#print axioms LatTailQ.mem_fltG
#print axioms LatTailQ.pw_fltG
#print axioms LatTailQ.fltG_nil
#print axioms LatTailQ.sub_zero_nn
#print axioms LatTailQ.tail_box
