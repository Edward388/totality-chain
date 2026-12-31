/-
  ns/Y0Bound.lean — T37 goal G795cnR3-S2m (the weighted size of the datum, uniformly in the truncation): for a datum given
  as a finite list L of (mode, vector) pairs and any nonnegative weight w on the modes,
      sum_{k in box R} w(k) |trunc_R (fieldOf L) k|  <=  sum_{(k, v) in L} w(k) |v|,
  for every box size R (w0_bound). |.| is the l1 size vabs of ns/VAbs, which is subadditive, so the sum of the entries of
  one mode has size at most the sum of their sizes (fold_a); truncation only removes modes (trunc_le); swapping the two
  sums and the delta property of the box (ns/BoxDelta.box_hd) collapse the box sum to the entries whose mode lies in
  the box (swap_a). With w = SW1.sw this bounds the s-weighted size Y of the starting state of every truncated run by
  Y0 L (y0_bound), the input the small-data run chain (ns/MidRunYJ, ns/MidRunMidY) needs uniformly in R.
    ta, ta_nn, step_a, fold_a      the entries of L seen at one mode
    trunc_le, term_a, box_a, swap_a, cut_a, w0_bound, Y0, y0_bound
  Lean 4 core plus ns/E0Bound, ns/MidY. Proofs by hand.
-/
import ns.E0Bound
import ns.MidY

namespace Y0Bound
open LibRat LibRing GalerkinQ FlatV TriZero BoxDelta E0Bound VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The entry e of L seen at the mode k, by its l1 size. -/
def ta (k : K3) (e : K3 × V) : Q := dl k e.1 (vabs e.2)

theorem ta_nn (k : K3) (e : K3 × V) : ratPos.nn (ta k e) :=
  if hk : k = e.1 then by
    show ratPos.nn (dl k e.1 (vabs e.2))
    rw [show dl k e.1 (vabs e.2) = vabs e.2 from FlatU.ite_t _ _ hk]
    exact vabs_nn _
  else by
    show ratPos.nn (dl k e.1 (vabs e.2))
    rw [show dl k e.1 (vabs e.2) = ratR.zero from FlatU.ite_f _ _ hk]
    exact ratPos.nn_zero

/-- **One step: |stp k acc e| <= |acc| + ta k e.** -/
theorem step_a (k : K3) (acc : V) (e : K3 × V) :
    ratPos.nn (A (A (vabs acc) (ta k e)) (N (vabs (stp k acc e)))) :=
  if hk : e.1 = k then by
    rw [show stp k acc e = vadd acc e.2 from FlatU.ite_t _ _ hk,
      show ta k e = vabs e.2 from FlatU.ite_t _ _ hk.symm]
    exact vabs_add acc e.2
  else by
    rw [show stp k acc e = acc from FlatU.ite_f _ _ hk,
      show ta k e = ratR.zero from FlatU.ite_f _ _ (fun h => hk h.symm)]
    generalize vabs acc = x
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero

/-- **|fold of L from acc at k| <= |acc| + sum_{e in L} ta k e.** -/
theorem fold_a (k : K3) : ∀ (L : List (K3 × V)) (acc : V),
    ratPos.nn (A (A (vabs acc) (lsumG (ta k) L)) (N (vabs (L.foldl (stp k) acc))))
  | [], acc => by
    show ratPos.nn (A (A (vabs acc) ratR.zero) (N (vabs acc)))
    generalize vabs acc = x
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  | e :: L, acc => by
    have ih := fold_a k L (stp k acc e)
    have hs := step_a k acc e
    show ratPos.nn (A (A (vabs acc) (A (ta k e) (lsumG (ta k) L))) (N (vabs (L.foldl (stp k) (stp k acc e)))))
    revert ih hs
    generalize vabs acc = a
    generalize ta k e = t
    generalize lsumG (ta k) L = S
    generalize vabs (stp k acc e) = a'
    generalize vabs (L.foldl (stp k) (stp k acc e)) = F
    intro ih hs
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ih hs)

/-- **Truncation does not increase the size at a mode.** -/
theorem trunc_le (R : Nat) (u : K3 → V) (k : K3) :
    ratPos.nn (A (vabs (u k)) (N (vabs (GalerkinCN.trunc R u k)))) :=
  if hb : inBox R k = true then by
    show ratPos.nn (A (vabs (u k)) (N (vabs (if inBox R k = true then u k else vz))))
    rw [FlatU.ite_t _ _ hb]
    generalize vabs (u k) = x
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  else by
    show ratPos.nn (A (vabs (u k)) (N (vabs (if inBox R k = true then u k else vz))))
    rw [FlatU.ite_f _ _ hb, PicardNext.vabs_vz]
    have h := vabs_nn (u k)
    revert h
    generalize vabs (u k) = x
    intro h
    exact PpLip.nn_eq (by lib_ring) h

/-- **One mode: w(k) |trunc_R (fieldOf L) k| <= w(k) sum_{e in L} ta k e.** -/
theorem term_a (w : K3 → Q) (hw : ∀ k, ratPos.nn (w k)) (R : Nat) (L : List (K3 × V)) (k : K3) :
    ratPos.nn (A (M (w k) (lsumG (ta k) L)) (N (M (w k) (vabs (GalerkinCN.trunc R (fieldOf L) k))))) := by
  have h := fold_a k L vz
  have ht := trunc_le R (fieldOf L) k
  rw [PicardNext.vabs_vz] at h
  have hk := hw k
  revert h ht hk
  show ratPos.nn (A (A ratR.zero (lsumG (ta k) L)) (N (vabs (L.foldl (stp k) vz)))) →
    ratPos.nn (A (vabs (L.foldl (stp k) vz)) (N (vabs (GalerkinCN.trunc R (fieldOf L) k)))) → ratPos.nn (w k) →
    ratPos.nn (A (M (w k) (lsumG (ta k) L)) (N (M (w k) (vabs (GalerkinCN.trunc R (fieldOf L) k)))))
  generalize lsumG (ta k) L = S
  generalize vabs (L.foldl (stp k) vz) = F
  generalize vabs (GalerkinCN.trunc R (fieldOf L) k) = G
  generalize w k = c
  intro h ht hk
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ hk (ratPos.nn_add _ _ h ht))

/-- **Summed over the box.** -/
theorem box_a (w : K3 → Q) (hw : ∀ k, ratPos.nn (w k)) (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (lsumK (fun k => M (w k) (lsumG (ta k) L)) (box R))
      (N (lsumK (fun k => M (w k) (vabs (GalerkinCN.trunc R (fieldOf L) k))) (box R)))) := by
  rw [← lsum_diff]
  exact GridCoer.lsum_nn _ (fun k => term_a w hw R L k) (box R)

/-- **Swap and collapse.** -/
theorem swap_a (w : K3 → Q) (R : Nat) (L : List (K3 × V)) :
    lsumK (fun k => M (w k) (lsumG (ta k) L)) (box R)
      = lsumG (fun e => if inBox R e.1 = true then M (w e.1) (vabs e.2) else ratR.zero) L := by
  rw [lsum_congr (fun k => M (w k) (lsumG (ta k) L)) (fun k => lsumG (fun e => dl k e.1 (M (w k) (vabs e.2))) L)
      (fun k => by
        rw [← lsumG_smul]
        refine lsumG_congr _ _ (fun e => ?_) L
        show M (w k) (dl k e.1 (vabs e.2)) = dl k e.1 (M (w k) (vabs e.2))
        exact if hk : k = e.1 then by
          rw [show dl k e.1 (vabs e.2) = vabs e.2 from FlatU.ite_t _ _ hk,
            show dl k e.1 (M (w k) (vabs e.2)) = M (w k) (vabs e.2) from FlatU.ite_t _ _ hk]
        else by
          rw [show dl k e.1 (vabs e.2) = ratR.zero from FlatU.ite_f _ _ hk,
            show dl k e.1 (M (w k) (vabs e.2)) = ratR.zero from FlatU.ite_f _ _ hk]
          generalize w k = c
          lib_ring) (box R),
    lsumK_eq, lsumG_swap]
  refine lsumG_congr _ _ (fun e => ?_) L
  rw [← lsumK_eq]
  exact box_hd R e.1 (fun k => M (w k) (vabs e.2))

theorem cut_a (w : K3 → Q) (hw : ∀ k, ratPos.nn (w k)) (R : Nat) (e : K3 × V) :
    ratPos.nn (A (M (w e.1) (vabs e.2)) (N (if inBox R e.1 = true then M (w e.1) (vabs e.2) else ratR.zero))) :=
  if hb : inBox R e.1 = true then by
    rw [FlatU.ite_t _ _ hb]
    exact PpLip.nn_eq (by generalize M (w e.1) (vabs e.2) = x; lib_ring) ratPos.nn_zero
  else by
    rw [FlatU.ite_f _ _ hb]
    exact PpLip.nn_eq (by generalize M (w e.1) (vabs e.2) = x; lib_ring)
      (ratPos.nn_mul _ _ (hw e.1) (vabs_nn e.2))

/-- **The weighted l1 size of the truncated datum is at most that of the list, for every R.** -/
theorem w0_bound (w : K3 → Q) (hw : ∀ k, ratPos.nn (w k)) (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (lsumG (fun e => M (w e.1) (vabs e.2)) L)
      (N (lsumK (fun k => M (w k) (vabs (GalerkinCN.trunc R (fieldOf L) k))) (box R)))) := by
  have h1 := box_a w hw R L
  rw [swap_a w R L] at h1
  have h2 : ratPos.nn (A (lsumG (fun e => M (w e.1) (vabs e.2)) L)
      (N (lsumG (fun e => if inBox R e.1 = true then M (w e.1) (vabs e.2) else ratR.zero) L))) := by
    rw [← lsumG_diff]
    exact lsumG_nn _ (fun e => cut_a w hw R e) L
  revert h1 h2
  generalize lsumG (fun e => M (w e.1) (vabs e.2)) L = B
  generalize lsumG (fun e => if inBox R e.1 = true then M (w e.1) (vabs e.2) else ratR.zero) L = C
  generalize lsumK (fun k => M (w k) (vabs (GalerkinCN.trunc R (fieldOf L) k))) (box R) = E
  intro h1 h2
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ h1 h2)

/-- The s-weighted size of the datum list. -/
def Y0 (L : List (K3 × V)) : Q := lsumG (fun e => M (SW1.sw e.1) (vabs e.2)) L

/-- **Y(trunc_R (fieldOf L)) <= Y0 L for every R.** -/
theorem y0_bound (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (Y0 L) (N (MidY.Yv R (GalerkinCN.trunc R (fieldOf L))))) :=
  w0_bound SW1.sw SW1.sw_nn R L

end Y0Bound

#print axioms Y0Bound.ta
#print axioms Y0Bound.ta_nn
#print axioms Y0Bound.step_a
#print axioms Y0Bound.fold_a
#print axioms Y0Bound.trunc_le
#print axioms Y0Bound.term_a
#print axioms Y0Bound.box_a
#print axioms Y0Bound.swap_a
#print axioms Y0Bound.cut_a
#print axioms Y0Bound.w0_bound
#print axioms Y0Bound.Y0
#print axioms Y0Bound.y0_bound
