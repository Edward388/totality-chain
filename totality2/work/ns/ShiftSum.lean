/-
  ns/ShiftSum.lean — T37 goal G795cnB-S3b (shifted sums over the box): for g >= 0 vanishing outside the box,
      sum_{k in box} g(k - p) <= sum_{q in box} g(q)                     (shift_le),
  from the delta property of the box (ns/BoxDelta.box_hd) and the swap of double sums (ns/LsumPerm.lsum_swap):
  sum_k g(k - p) = sum_q g(q) [q + p in box]. Hence for L >= 0 the convolution bound
      sum_{k in box} sum_{p in box} L_p g(k - p) <= (sum_p L_p) (sum_q g(q))  (conv_le),
  the reindexing step of the l^1 bound of the nonlinearity (no list without duplicates needed).
    kadd, sub_iff                 k - p = q iff k = q + p
    lsum_le, lsum_mul, lsum_nn    monotonicity, constant factor, nonnegativity
    one_pt                        g(k - p) as a delta sum over the box
    shift_eq, shift_le            the shifted sum
    conv_le                       the convolution bound
  Lean 4 core plus ns/BoxDelta. Proofs by hand.
-/
import ns.BoxDelta

namespace ShiftSum
open LibRat LibRing LibInt GalerkinQ FlatV TriZero BoxDelta LsumPerm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

def kadd (q p : K3) : K3 := (q.1 + p.1, q.2.1 + p.2.1, q.2.2 + p.2.2)

/-- **q = k - p iff k = q + p.** -/
theorem sub_iff (q k p : K3) : q = ksub k p ↔ k = kadd q p := by
  constructor
  · intro h
    rw [h]
    show k = (k.1 - p.1 + p.1, k.2.1 - p.2.1 + p.2.1, k.2.2 - p.2.2 + p.2.2)
    have e1 : k.1 - p.1 + p.1 = k.1 := by lib_int
    have e2 : k.2.1 - p.2.1 + p.2.1 = k.2.1 := by lib_int
    have e3 : k.2.2 - p.2.2 + p.2.2 = k.2.2 := by lib_int
    rw [e1, e2, e3]
  · intro h
    rw [h]
    show q = (q.1 + p.1 - p.1, q.2.1 + p.2.1 - p.2.1, q.2.2 + p.2.2 - p.2.2)
    have e1 : q.1 + p.1 - p.1 = q.1 := by lib_int
    have e2 : q.2.1 + p.2.1 - p.2.1 = q.2.1 := by lib_int
    have e3 : q.2.2 + p.2.2 - p.2.2 = q.2.2 := by lib_int
    rw [e1, e2, e3]

/-- **Termwise comparison.** -/
theorem lsum_le (f h : K3 → Q) (hfh : ∀ q, ratPos.nn (A (f q) (N (h q)))) :
    ∀ l : List K3, ratPos.nn (A (lsumK f l) (N (lsumK h l)))
  | [] => nn_eq _ ratR.zero (by show A ratR.zero (N ratR.zero) = ratR.zero; lib_ring) ratPos.nn_zero
  | q :: qs => by
    show ratPos.nn (A (A (f q) (lsumK f qs)) (N (A (h q) (lsumK h qs))))
    have ih := lsum_le f h hfh qs
    exact nn_eq _ (A (A (f q) (N (h q))) (A (lsumK f qs) (N (lsumK h qs)))) (by
      generalize f q = a
      generalize h q = b
      generalize lsumK f qs = c
      generalize lsumK h qs = d
      lib_ring) (ratPos.nn_add _ _ (hfh q) ih)

/-- **A constant factor.** -/
theorem lsum_mul (c : Q) (f : K3 → Q) : ∀ l : List K3, lsumK (fun q => M c (f q)) l = M c (lsumK f l)
  | [] => by
    show ratR.zero = M c ratR.zero
    lib_ring
  | q :: qs => by
    show A (M c (f q)) (lsumK (fun q => M c (f q)) qs) = M c (A (f q) (lsumK f qs))
    rw [lsum_mul c f qs]
    generalize f q = a
    generalize lsumK f qs = b
    lib_ring

theorem lsum_nn (f : K3 → Q) (hf : ∀ k, ratPos.nn (f k)) : ∀ L : List K3, ratPos.nn (lsumK f L)
  | [] => ratPos.nn_zero
  | k :: ks => ratPos.nn_add _ _ (hf k) (lsum_nn f hf ks)

/-- **g(x) as a delta sum over the box, for g vanishing outside the box.** -/
theorem one_pt (R : Nat) (g : K3 → Q) (hs : ∀ q, inBox R q = false → g q = ratR.zero) (x : K3) :
    lsumK (fun q => dl q x (g q)) (box R) = g x := by
  rw [box_hd R x g]
  cases hb : inBox R x with
  | true => rfl
  | false => exact (hs x hb).symm

/-- **The shifted sum: sum_k g(k - p) = sum_q g(q) [q + p in box].** -/
theorem shift_eq (R : Nat) (g : K3 → Q) (hs : ∀ q, inBox R q = false → g q = ratR.zero) (p : K3) :
    lsumK (fun k => g (ksub k p)) (box R)
      = lsumK (fun q => if inBox R (kadd q p) = true then g q else ratR.zero) (box R) := by
  refine (lsum_congr (fun k => g (ksub k p)) (fun k => lsumK (fun q => dl q (ksub k p) (g q)) (box R))
    (fun k => (one_pt R g hs (ksub k p)).symm) (box R)).trans ?_
  refine (lsum_swap (fun k q => dl q (ksub k p) (g q)) (box R) (box R)).trans ?_
  apply lsum_congr
  intro q
  refine (lsum_congr (fun k => dl q (ksub k p) (g q)) (fun k => dl k (kadd q p) (g q))
    (fun k => ite_iff (sub_iff q k p) (g q) ratR.zero) (box R)).trans ?_
  exact box_hd R (kadd q p) (fun _ => g q)

/-- **The shifted sum is at most the sum.** -/
theorem shift_le (R : Nat) (g : K3 → Q) (hg : ∀ q, ratPos.nn (g q))
    (hs : ∀ q, inBox R q = false → g q = ratR.zero) (p : K3) :
    ratPos.nn (A (lsumK g (box R)) (N (lsumK (fun k => g (ksub k p)) (box R)))) := by
  rw [shift_eq R g hs p]
  apply lsum_le
  intro q
  cases inBox R (kadd q p) with
  | true =>
    show ratPos.nn (A (g q) (N (g q)))
    exact nn_eq _ ratR.zero (by generalize g q = a; lib_ring) ratPos.nn_zero
  | false =>
    show ratPos.nn (A (g q) (N ratR.zero))
    exact nn_eq _ (g q) (by generalize g q = a; lib_ring) (hg q)

/-- **The convolution bound: sum_k sum_p L_p g(k - p) <= (sum L)(sum g).** -/
theorem conv_le (R : Nat) (L g : K3 → Q) (hL : ∀ q, ratPos.nn (L q)) (hg : ∀ q, ratPos.nn (g q))
    (hs : ∀ q, inBox R q = false → g q = ratR.zero) :
    ratPos.nn (A (M (lsumK L (box R)) (lsumK g (box R)))
      (N (lsumK (fun k => lsumK (fun p => M (L p) (g (ksub k p))) (box R)) (box R)))) := by
  have eS : lsumK (fun k => lsumK (fun p => M (L p) (g (ksub k p))) (box R)) (box R)
      = lsumK (fun p => M (L p) (lsumK (fun k => g (ksub k p)) (box R))) (box R) :=
    (lsum_swap (fun k p => M (L p) (g (ksub k p))) (box R) (box R)).trans
      (lsum_congr _ _ (fun p => lsum_mul (L p) (fun k => g (ksub k p)) (box R)) (box R))
  rw [eS]
  have e : M (lsumK L (box R)) (lsumK g (box R)) = lsumK (fun p => M (L p) (lsumK g (box R))) (box R) := by
    rw [lsum_congr (fun p => M (L p) (lsumK g (box R))) (fun p => M (lsumK g (box R)) (L p))
      (fun p => by generalize L p = a; generalize lsumK g (box R) = b; lib_ring) (box R)]
    rw [lsum_mul (lsumK g (box R)) L (box R)]
    generalize lsumK L (box R) = a
    generalize lsumK g (box R) = b
    lib_ring
  rw [e]
  apply lsum_le
  intro p
  exact nn_eq _ (M (L p) (A (lsumK g (box R)) (N (lsumK (fun k => g (ksub k p)) (box R))))) (by
    generalize L p = a
    generalize lsumK g (box R) = b
    generalize lsumK (fun k => g (ksub k p)) (box R) = c
    lib_ring) (ratPos.nn_mul _ _ (hL p) (shift_le R g hg hs p))

end ShiftSum

#print axioms ShiftSum.nn_eq
#print axioms ShiftSum.kadd
#print axioms ShiftSum.sub_iff
#print axioms ShiftSum.lsum_le
#print axioms ShiftSum.lsum_mul
#print axioms ShiftSum.lsum_nn
#print axioms ShiftSum.one_pt
#print axioms ShiftSum.shift_eq
#print axioms ShiftSum.shift_le
#print axioms ShiftSum.conv_le
