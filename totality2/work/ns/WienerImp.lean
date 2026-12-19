/-
  ns/WienerImp.lean — T37 goal G795cnB-S4c2 (the two inputs of the Wiener step): for mode vectors with
      c a'_k = b_k + h N_k   (c >= 0, h >= 0)     one has    c |a'_k| <= |b_k| + h |N_k|          (rel_step)
  in the exact l^1 size of ns/VAbs, and for u supported in the box (u q = 0 off the box)
      sum_{k in box} |nonlin R u k| <= 48 X D,   X = sum |u_k|,   D = sum |k|^2 |u_k|         (nonlin_sum)
  from ns/NonlinBd (per mode, 6 components), ns/NonlinSum (convolution) and ns/AbsSq (|k|_1 <= |k|^2).
    rel_step                 the pointwise inequality
    mem_filter, box_in       a mode of box R is in the box
    lsum_le_mem              sums over the box with hypotheses on its members
    c48, c6_nn, c24_nn, c48_nn'   the constants
    gw_eq                    |q|_1 L_q in the form of ns/AbsSq
    nonlin_sum               the statement
  Lean 4 core plus ns/VAbs, ns/NonlinSum, ns/AbsSq, ns/HalfBasis, ns/ProjDiv. Proofs by hand.
-/
import ns.VAbs
import ns.NonlinSum
import ns.AbsSq
import ns.HalfBasis
import ns.ProjDiv

namespace WienerImp
open LibRat LibRing GalerkinQ FlatV BdLip CxBd VsumBd NonlinBd ShiftSum VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **c |a'| <= |b| + h |N| when c a' = b + h N.** -/
theorem rel_step (c h : Q) (hc : ratPos.nn c) (hh : ratPos.nn h) (a' b Nk : V) (e : vsc c a' = vadd b (vsc h Nk)) :
    ratPos.nn (A (A (vabs b) (M h (vabs Nk))) (N (M c (vabs a')))) := by
  have g1 := vabs_sc_ge c a' hc
  rw [e] at g1
  have g2 := vabs_add b (vsc h Nk)
  have g3 := vabs_sc_le h Nk hh
  exact ShiftSum.nn_eq _ (A (A (A (vabs (vadd b (vsc h Nk))) (N (M c (vabs a'))))
      (A (A (vabs b) (vabs (vsc h Nk))) (N (vabs (vadd b (vsc h Nk))))))
      (A (M h (vabs Nk)) (N (vabs (vsc h Nk))))) (by
      generalize vabs (vadd b (vsc h Nk)) = p
      generalize vabs (vsc h Nk) = q
      generalize vabs b = r
      generalize vabs Nk = s
      generalize vabs a' = t
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ g1 g2) g3)

theorem mem_filter {α : Type} (p : α → Bool) (x : α) : ∀ l : List α, x ∈ l.filter p → p x = true
  | [], h => nomatch h
  | y :: ys, h => by
    cases hy : p y with
    | true =>
      have h' : x ∈ y :: ys.filter p := by
        have e : (y :: ys).filter p = y :: ys.filter p := by
          show (match p y with | true => y :: ys.filter p | false => ys.filter p) = _
          rw [hy]
        rw [← e]
        exact h
      cases h' with
      | head => exact hy
      | tail _ h'' => exact mem_filter p x ys h''
    | false =>
      have e : (y :: ys).filter p = ys.filter p := by
        show (match p y with | true => y :: ys.filter p | false => ys.filter p) = _
        rw [hy]
      rw [e] at h
      exact mem_filter p x ys h

/-- **A mode of box R is in the box.** -/
theorem box_in (R : Nat) (k : K3) (hk : k ∈ box R) : inBox R k = true := mem_filter _ k _ hk

/-- **Termwise comparison on the members.** -/
theorem lsum_le_mem (f g : K3 → Q) : ∀ l : List K3, (∀ q, q ∈ l → ratPos.nn (A (f q) (N (g q)))) →
    ratPos.nn (A (lsumK f l) (N (lsumK g l)))
  | [], _ => ShiftSum.nn_eq _ ratR.zero (by show A ratR.zero (N ratR.zero) = ratR.zero; lib_ring) ratPos.nn_zero
  | q :: qs, h => by
    show ratPos.nn (A (A (f q) (lsumK f qs)) (N (A (g q) (lsumK g qs))))
    have ih := lsum_le_mem f g qs (fun r hr => h r (List.Mem.tail _ hr))
    exact ShiftSum.nn_eq _ (A (A (f q) (N (g q))) (A (lsumK f qs) (N (lsumK g qs)))) (by
      generalize f q = a
      generalize g q = b
      generalize lsumK f qs = c
      generalize lsumK g qs = d
      lib_ring) (ratPos.nn_add _ _ (h q (List.Mem.head _)) ih)

theorem gw_eq (L : K3 → Q) (q : K3) :
    NonlinSum.gw L q = M (A (A (qAbs q.1) (qAbs q.2.1)) (qAbs q.2.2)) (L q) := by
  unfold NonlinSum.gw
  generalize qAbs q.1 = a
  generalize qAbs q.2.1 = b
  generalize qAbs q.2.2 = c
  generalize L q = x
  lib_ring

/-- The constant 48 = 6 * 4 * 2. -/
def c48 : Q :=
  M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
    (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A ratR.one ratR.one)

theorem c6_nn : ratPos.nn (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
    ex_one_nn) ex_one_nn) ex_one_nn) ex_one_nn

theorem c24_nn : ratPos.nn (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
    (A ratR.one (A (A ratR.one ratR.one) ratR.one))) :=
  ratPos.nn_mul _ _ c6_nn (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) ex_one_nn))

theorem c48_nn' : ratPos.nn (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
    (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A ratR.one ratR.one)) :=
  ratPos.nn_mul _ _ c24_nn (ratPos.nn_add _ _ ex_one_nn ex_one_nn)

/-- **The l^1 size of the nonlinearity over the box is at most 48 X D.** -/
theorem nonlin_sum (R : Nat) (u : K3 → V) (hs : ∀ q, inBox R q = false → vabs (u q) = ratR.zero) :
    ratPos.nn (A (M c48 (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))))
      (N (lsumK (fun k => vabs (nonlin R u k)) (box R)))) := by
  have hL : ∀ p, ratPos.nn (vabs (u p)) := fun p => vabs_nn (u p)
  have hu : ∀ p, VBd (u p) (vabs (u p)) := fun p => vbd_vabs (u p)
  have t1 : ratPos.nn (A (lsumK (fun k => M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (qsum (box R) (triB (fun q => vabs (u q)) k))) (box R))
      (N (lsumK (fun k => vabs (nonlin R u k)) (box R)))) := by
    apply lsum_le_mem
    intro k hk
    have hk2 : k2 k ≠ zeroQ := ProjDiv.k2_nz k (HalfBasis.k_nz R k (box_in R k hk))
    have v := vabs_le _ _ (vbd_nonlin R u (fun q => vabs (u q)) hu hL k hk2)
    exact ShiftSum.nn_eq _ _ (by
      generalize qsum (box R) (triB (fun q => vabs (u q)) k) = S
      generalize vabs (nonlin R u k) = T
      lib_ring) v
  have t2 := NonlinSum.sum_le R (fun q => vabs (u q)) hL hs
  have t3 : ratPos.nn (A (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))
      (N (lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R)))) := by
    rw [lsum_congr (NonlinSum.gw (fun q => vabs (u q)))
      (fun q => M (A (A (qAbs q.1) (qAbs q.2.1)) (qAbs q.2.2)) (vabs (u q))) (gw_eq _) (box R)]
    exact AbsSq.wsum_le (fun q => vabs (u q)) hL (box R)
  have hX := lsum_nn _ hL (box R)
  rw [lsum_mul] at t1
  unfold c48
  exact ShiftSum.nn_eq _ (A (A (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (lsumK (fun k => qsum (box R) (triB (fun q => vabs (u q)) k)) (box R)))
        (N (lsumK (fun k => vabs (nonlin R u k)) (box R))))
      (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one)))
        (A (A (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R)))
          (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R))))
          (N (lsumK (fun k => qsum (box R) (triB (fun q => vabs (u q)) k)) (box R))))))
      (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A ratR.one ratR.one))
        (M (lsumK (fun q => vabs (u q)) (box R))
          (A (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) (N (lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R)))))))
    (by
      generalize lsumK (fun k => qsum (box R) (triB (fun q => vabs (u q)) k)) (box R) = S
      generalize lsumK (fun k => vabs (nonlin R u k)) (box R) = T
      generalize lsumK (fun q => vabs (u q)) (box R) = X
      generalize lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R) = G
      generalize lsumK (fun q => M (k2 q) (vabs (u q))) (box R) = D
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 (ratPos.nn_mul _ _ c24_nn t2))
      (ratPos.nn_mul _ _ c48_nn' (ratPos.nn_mul _ _ hX t3)))

end WienerImp

#print axioms WienerImp.rel_step
#print axioms WienerImp.mem_filter
#print axioms WienerImp.box_in
#print axioms WienerImp.lsum_le_mem
#print axioms WienerImp.gw_eq
#print axioms WienerImp.c48
#print axioms WienerImp.c6_nn
#print axioms WienerImp.c24_nn
#print axioms WienerImp.c48_nn'
#print axioms WienerImp.nonlin_sum
