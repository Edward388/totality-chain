/-
  T330 piece 2719. found/Pnp2719 -- H67 path (i), piece K6f-16a: the round circuit does not depend on the points.
  The round circuit of Pnp2718 takes the earlier points ps as a parameter, but uses them only through the lengths
  (Qof f (ps, y)).length that pick the circuits Cf m. These lengths are qlen n (|ps| + 1) for points of length n + 1
  (Pnp2684.len_Qof). So the circuit and its final bit formulas are the same for any two point lists of the same
  length whose points have length n + 1 (roundC_same, roundB_same): one fixed circuit per round, independent of
  the input. Function arguments are compared pointwise (mapL_ext, rowsF_ext), without function extensionality.
    * mapL_ext, rowsF_ext, chR_congr, thrC_congr, seqC_congr, ansW_congr, candC_congr, candOf_congr, baseOf_congr,
      allC_congr, roundC_congr, roundB_congr, qof_same, roundC_same, roundB_same.
  CIC dependence: none.
-/
import found.Pnp2718
namespace Found.Pnp2719
set_option autoImplicit false
open Found.Pnp679 (Circ)
open Found.Pnp314 (FmV)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2679 (Qof)
open Found.Pnp2702 (rowsF upto)

theorem mapL_ext {A B : Type} (g1 g2 : A -> B) (h : forall a, g1 a = g2 a) : forall l : List A, mapL g1 l = mapL g2 l
  | [] => rfl
  | a :: l => by
    show g1 a :: mapL g1 l = g2 a :: mapL g2 l
    rw [h a, mapL_ext g1 g2 h l]

theorem rowsF_ext (K S : Nat) (a1 a2 : Nat -> V) (h : forall i, a1 i = a2 i) : forall M, rowsF K S a1 M = rowsF K S a2 M
  | 0 => rfl
  | M + 1 => by
    show rowsF K S a1 M ++ Found.Pnp2702.rowF K S M a1 = rowsF K S a2 M ++ Found.Pnp2702.rowF K S M a2
    rw [rowsF_ext K S a1 a2 h M]
    unfold Found.Pnp2702.rowF
    rw [mapL_ext (Found.Pnp2702.cellF K S M a1) (Found.Pnp2702.cellF K S M a2) (fun j => by
      cases j with
      | zero => rfl
      | succ j => show FmV.or (FmV.and (a1 M) _) _ = FmV.or (FmV.and (a2 M) _) _; rw [h M]) (upto S)]

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (ps ps' : List (List Bool))

theorem chR_congr (W : List (List Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (m : Nat) (C1 : Circ) :
    Found.Pnp2713.chR n L l f Cf k base W ps y g m C1 = Found.Pnp2713.chR n L l f Cf k base W ps' y g m C1 := by
  unfold Found.Pnp2713.chR; rw [hq]

theorem thrC_congr (W : List (List Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (m : Nat) (C1 : Circ) :
    Found.Pnp2713.thrC n L l f Cf k base W ps y g hh m C1 = Found.Pnp2713.thrC n L l f Cf k base W ps' y g hh m C1 := by
  unfold Found.Pnp2713.thrC; rw [chR_congr n L l f Cf k base g ps ps' W y hq]

theorem thrO_congr (W : List (List Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (m : Nat) (C1 : Circ) :
    Found.Pnp2713.thrO n L l f Cf k base W ps y g hh m C1 = Found.Pnp2713.thrO n L l f Cf k base W ps' y g hh m C1 := by
  unfold Found.Pnp2713.thrO; rw [chR_congr n L l f Cf k base g ps ps' W y hq]

theorem seqC_congr (W : List (List Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (G0 : Circ) :
    forall m, Found.Pnp2713.seqC n L l f Cf k base W ps y g hh G0 m = Found.Pnp2713.seqC n L l f Cf k base W ps' y g hh G0 m
  | 0 => rfl
  | m + 1 => by
    show Found.Pnp2713.thrC n L l f Cf k base W ps y g hh m (Found.Pnp2713.seqC n L l f Cf k base W ps y g hh G0 m) =
      Found.Pnp2713.thrC n L l f Cf k base W ps' y g hh m (Found.Pnp2713.seqC n L l f Cf k base W ps' y g hh G0 m)
    rw [seqC_congr W y hq G0 m, thrC_congr n L l f Cf k base g hh ps ps' W y hq]

theorem ansW_congr (W : List (List Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (G0 : Circ) (i : Nat) :
    Found.Pnp2714.ansW n L l f Cf k base W ps y g hh G0 M i = Found.Pnp2714.ansW n L l f Cf k base W ps' y g hh G0 M i := by
  unfold Found.Pnp2714.ansW Found.Pnp2713.outW
  rw [seqC_congr n L l f Cf k base g hh ps ps' W y hq G0 i, thrO_congr n L l f Cf k base g hh ps ps' W y hq]

theorem candC_congr (W : List (List Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (G0 : Circ) :
    Found.Pnp2714.candC n L l f Cf k base W ps y g hh G0 M = Found.Pnp2714.candC n L l f Cf k base W ps' y g hh G0 M := by
  unfold Found.Pnp2714.candC
  rw [seqC_congr n L l f Cf k base g hh ps ps' W y hq G0 M,
    rowsF_ext _ (M + 1) _ _ (ansW_congr n L l f Cf k base g hh M ps ps' W y hq G0) M]

variable (W0 : List (List Nat))

theorem candOf_congr (C : Circ) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y = Found.Pnp2717.candOf n L l f Cf k base W0 ps' g hh M C y :=
  candC_congr n L l f Cf k base g hh M ps ps' _ y hq _

theorem baseOf_congr (C : Circ) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2717.baseOf n L l f Cf k base W0 ps g hh M C y = Found.Pnp2717.baseOf n L l f Cf k base W0 ps' g hh M C y := by
  unfold Found.Pnp2717.baseOf
  rw [seqC_congr n L l f Cf k base g hh ps ps' _ y hq _ M]

theorem allC_congr : forall (ys : List (List Bool)) (C : Circ),
    (forall y, List.Mem y ys -> (Qof f (ps, y)).length = (Qof f (ps', y)).length) ->
    Found.Pnp2717.allC n L l f Cf k base W0 ps g hh M ys C = Found.Pnp2717.allC n L l f Cf k base W0 ps' g hh M ys C
  | [], _, _ => rfl
  | y :: ys, C, hq => by
    show ((Found.Pnp2717.allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y)).1,
        (Found.Pnp2717.baseOf n L l f Cf k base W0 ps g hh M C y, y) ::
          (Found.Pnp2717.allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y)).2) =
      ((Found.Pnp2717.allC n L l f Cf k base W0 ps' g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps' g hh M C y)).1,
        (Found.Pnp2717.baseOf n L l f Cf k base W0 ps' g hh M C y, y) ::
          (Found.Pnp2717.allC n L l f Cf k base W0 ps' g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps' g hh M C y)).2)
    rw [candOf_congr n L l f Cf k base g hh M ps ps' W0 C y (hq y (.head _)),
      baseOf_congr n L l f Cf k base g hh M ps ps' W0 C y (hq y (.head _)),
      allC_congr ys _ (fun y' hy' => hq y' (.tail _ hy'))]

theorem roundC_congr (C : Circ) (y1 : List Bool) (ys : List (List Bool))
    (hq : forall y, List.Mem y (y1 :: ys) -> (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2718.roundC n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2718.roundC n L l f Cf k base W0 ps' g hh M C y1 ys := by
  unfold Found.Pnp2718.roundC
  rw [allC_congr n L l f Cf k base g hh M ps ps' W0 (y1 :: ys) C hq,
    baseOf_congr n L l f Cf k base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    candOf_congr n L l f Cf k base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    allC_congr n L l f Cf k base g hh M ps ps' W0 ys _ (fun y' hy' => hq y' (.tail _ hy'))]

theorem roundB_congr (C : Circ) (y1 : List Bool) (ys : List (List Bool))
    (hq : forall y, List.Mem y (y1 :: ys) -> (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2718.roundB n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2718.roundB n L l f Cf k base W0 ps' g hh M C y1 ys := by
  unfold Found.Pnp2718.roundB
  rw [allC_congr n L l f Cf k base g hh M ps ps' W0 (y1 :: ys) C hq,
    baseOf_congr n L l f Cf k base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    candOf_congr n L l f Cf k base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    allC_congr n L l f Cf k base g hh M ps ps' W0 ys _ (fun y' hy' => hq y' (.tail _ hy'))]

theorem qof_same (hps : forall z, List.Mem z ps -> z.length = n + 1) (hps' : forall z, List.Mem z ps' -> z.length = n + 1)
    (hl : ps.length = ps'.length) (y : List Bool) (hy : y.length = n + 1) :
    (Qof f (ps, y)).length = (Qof f (ps', y)).length := by
  rw [Found.Pnp2684.len_Qof n f (ps, y) hps hy, Found.Pnp2684.len_Qof n f (ps', y) hps' hy]
  show Found.Pnp2684.qlen n (ps.length + 1) = Found.Pnp2684.qlen n (ps'.length + 1)
  rw [hl]

/-- **One fixed circuit per round.** -/
theorem roundC_same (hps : forall z, List.Mem z ps -> z.length = n + 1) (hps' : forall z, List.Mem z ps' -> z.length = n + 1)
    (hl : ps.length = ps'.length) (C : Circ) (y1 : List Bool) (ys : List (List Bool))
    (hy : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1) :
    Found.Pnp2718.roundC n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2718.roundC n L l f Cf k base W0 ps' g hh M C y1 ys /\
    Found.Pnp2718.roundB n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2718.roundB n L l f Cf k base W0 ps' g hh M C y1 ys :=
  ⟨roundC_congr n L l f Cf k base g hh M ps ps' W0 C y1 ys (fun y h => qof_same n f ps ps' hps hps' hl y (hy y h)),
   roundB_congr n L l f Cf k base g hh M ps ps' W0 C y1 ys (fun y h => qof_same n f ps ps' hps hps' hl y (hy y h))⟩
end

end Found.Pnp2719

#print axioms Found.Pnp2719.mapL_ext
#print axioms Found.Pnp2719.rowsF_ext
#print axioms Found.Pnp2719.chR_congr
#print axioms Found.Pnp2719.thrC_congr
#print axioms Found.Pnp2719.thrO_congr
#print axioms Found.Pnp2719.seqC_congr
#print axioms Found.Pnp2719.ansW_congr
#print axioms Found.Pnp2719.candC_congr
#print axioms Found.Pnp2719.candOf_congr
#print axioms Found.Pnp2719.baseOf_congr
#print axioms Found.Pnp2719.allC_congr
#print axioms Found.Pnp2719.roundC_congr
#print axioms Found.Pnp2719.roundB_congr
#print axioms Found.Pnp2719.qof_same
#print axioms Found.Pnp2719.roundC_same
