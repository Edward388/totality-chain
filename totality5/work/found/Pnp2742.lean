/-
  T330 piece 2742. found/Pnp2742 -- H67 path (i), piece K6f-20f1: the value-wire round circuit does not depend on the
  points. The value-wire round circuit of Pnp2741 uses the earlier points ps only through the lengths
  (Qof f (ps, y)).length that pick the circuits Cf m, as in Pnp2719. So it is the same for any two point lists of the
  same length whose points have length n + 1 (roundC_same, the value-wire form of Pnp2719.roundC_same).
    * chR_congr, thrC_congr, thrO_congr, seqC_congr, ansW_congr, candC_congr, candOf_congr, baseOf_congr, allC_congr,
      roundC_congr, roundB_congr, qof_same, roundC_same.
  CIC dependence: none.
-/
import found.Pnp2741
namespace Found.Pnp2742
set_option autoImplicit false
open Found.Pnp679 (Circ)
open Found.Pnp314 (FmV)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2679 (Qof)
open Found.Pnp2702 (rowsF upto)
open Found.Pnp2719 (mapL_ext rowsF_ext)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (ps ps' : List (List Bool))

theorem chR_congr (W : List (Prod (List Nat) Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (m : Nat) (C1 : Circ) :
    Found.Pnp2737.chR n L l f Cf W ps y g m C1 = Found.Pnp2737.chR n L l f Cf W ps' y g m C1 := by
  unfold Found.Pnp2737.chR; rw [hq]

theorem thrC_congr (W : List (Prod (List Nat) Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (m : Nat) (C1 : Circ) :
    Found.Pnp2737.thrC n L l f Cf W ps y g hh m C1 = Found.Pnp2737.thrC n L l f Cf W ps' y g hh m C1 := by
  unfold Found.Pnp2737.thrC; rw [chR_congr n L l f Cf g ps ps' W y hq]

theorem thrO_congr (W : List (Prod (List Nat) Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (m : Nat) (C1 : Circ) :
    Found.Pnp2737.thrO n L l f Cf W ps y g hh m C1 = Found.Pnp2737.thrO n L l f Cf W ps' y g hh m C1 := by
  unfold Found.Pnp2737.thrO; rw [chR_congr n L l f Cf g ps ps' W y hq]

theorem seqC_congr (W : List (Prod (List Nat) Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (G0 : Circ) :
    forall m, Found.Pnp2737.seqC n L l f Cf W ps y g hh G0 m = Found.Pnp2737.seqC n L l f Cf W ps' y g hh G0 m
  | 0 => rfl
  | m + 1 => by
    show Found.Pnp2737.thrC n L l f Cf W ps y g hh m (Found.Pnp2737.seqC n L l f Cf W ps y g hh G0 m) =
      Found.Pnp2737.thrC n L l f Cf W ps' y g hh m (Found.Pnp2737.seqC n L l f Cf W ps' y g hh G0 m)
    rw [seqC_congr W y hq G0 m, thrC_congr n L l f Cf g hh ps ps' W y hq]

theorem ansW_congr (W : List (Prod (List Nat) Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (G0 : Circ) (i : Nat) :
    Found.Pnp2738.ansW n L l f Cf W ps y g hh G0 M i = Found.Pnp2738.ansW n L l f Cf W ps' y g hh G0 M i := by
  unfold Found.Pnp2738.ansW Found.Pnp2737.outW
  rw [seqC_congr n L l f Cf g hh ps ps' W y hq G0 i, thrO_congr n L l f Cf g hh ps ps' W y hq]

theorem candC_congr (W : List (Prod (List Nat) Nat)) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) (G0 : Circ) :
    Found.Pnp2738.candC n L l f Cf W ps y g hh G0 M = Found.Pnp2738.candC n L l f Cf W ps' y g hh G0 M := by
  unfold Found.Pnp2738.candC
  rw [seqC_congr n L l f Cf g hh ps ps' W y hq G0 M,
    rowsF_ext _ (M + 1) _ _ (ansW_congr n L l f Cf g hh M ps ps' W y hq G0) M]

variable (W0 : List (Prod (List Nat) Nat))

theorem candOf_congr (C : Circ) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y = Found.Pnp2740.candOf n L l f Cf base W0 ps' g hh M C y :=
  candC_congr n L l f Cf g hh M ps ps' _ y hq _

theorem baseOf_congr (C : Circ) (y : List Bool) (hq : (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2740.baseOf n L l f Cf base W0 ps g hh M C y = Found.Pnp2740.baseOf n L l f Cf base W0 ps' g hh M C y := by
  unfold Found.Pnp2740.baseOf
  rw [seqC_congr n L l f Cf g hh ps ps' _ y hq _ M]

theorem allC_congr : forall (ys : List (List Bool)) (C : Circ),
    (forall y, List.Mem y ys -> (Qof f (ps, y)).length = (Qof f (ps', y)).length) ->
    Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys C = Found.Pnp2740.allC n L l f Cf base W0 ps' g hh M ys C
  | [], _, _ => rfl
  | y :: ys, C, hq => by
    show ((Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y)).1,
        (Found.Pnp2740.baseOf n L l f Cf base W0 ps g hh M C y, y) ::
          (Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y)).2) =
      ((Found.Pnp2740.allC n L l f Cf base W0 ps' g hh M ys (Found.Pnp2740.candOf n L l f Cf base W0 ps' g hh M C y)).1,
        (Found.Pnp2740.baseOf n L l f Cf base W0 ps' g hh M C y, y) ::
          (Found.Pnp2740.allC n L l f Cf base W0 ps' g hh M ys (Found.Pnp2740.candOf n L l f Cf base W0 ps' g hh M C y)).2)
    rw [candOf_congr n L l f Cf base g hh M ps ps' W0 C y (hq y (.head _)),
      baseOf_congr n L l f Cf base g hh M ps ps' W0 C y (hq y (.head _)),
      allC_congr ys _ (fun y' hy' => hq y' (.tail _ hy'))]

theorem roundC_congr (C : Circ) (y1 : List Bool) (ys : List (List Bool))
    (hq : forall y, List.Mem y (y1 :: ys) -> (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2741.roundC n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2741.roundC n L l f Cf k base W0 ps' g hh M C y1 ys := by
  unfold Found.Pnp2741.roundC
  rw [allC_congr n L l f Cf base g hh M ps ps' W0 (y1 :: ys) C hq,
    baseOf_congr n L l f Cf base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    candOf_congr n L l f Cf base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    allC_congr n L l f Cf base g hh M ps ps' W0 ys _ (fun y' hy' => hq y' (.tail _ hy'))]

theorem roundB_congr (C : Circ) (y1 : List Bool) (ys : List (List Bool))
    (hq : forall y, List.Mem y (y1 :: ys) -> (Qof f (ps, y)).length = (Qof f (ps', y)).length) :
    Found.Pnp2741.roundB n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2741.roundB n L l f Cf k base W0 ps' g hh M C y1 ys := by
  unfold Found.Pnp2741.roundB
  rw [allC_congr n L l f Cf base g hh M ps ps' W0 (y1 :: ys) C hq,
    baseOf_congr n L l f Cf base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    candOf_congr n L l f Cf base g hh M ps ps' W0 C y1 (hq y1 (.head _)),
    allC_congr n L l f Cf base g hh M ps ps' W0 ys _ (fun y' hy' => hq y' (.tail _ hy'))]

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
    Found.Pnp2741.roundC n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2741.roundC n L l f Cf k base W0 ps' g hh M C y1 ys /\
    Found.Pnp2741.roundB n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2741.roundB n L l f Cf k base W0 ps' g hh M C y1 ys :=
  ⟨roundC_congr n L l f Cf k base g hh M ps ps' W0 C y1 ys (fun y h => qof_same n f ps ps' hps hps' hl y (hy y h)),
   roundB_congr n L l f Cf k base g hh M ps ps' W0 C y1 ys (fun y h => qof_same n f ps ps' hps hps' hl y (hy y h))⟩
end

end Found.Pnp2742

#print axioms Found.Pnp2742.chR_congr
#print axioms Found.Pnp2742.thrC_congr
#print axioms Found.Pnp2742.thrO_congr
#print axioms Found.Pnp2742.seqC_congr
#print axioms Found.Pnp2742.ansW_congr
#print axioms Found.Pnp2742.candC_congr
#print axioms Found.Pnp2742.candOf_congr
#print axioms Found.Pnp2742.baseOf_congr
#print axioms Found.Pnp2742.allC_congr
#print axioms Found.Pnp2742.roundC_congr
#print axioms Found.Pnp2742.roundB_congr
#print axioms Found.Pnp2742.qof_same
#print axioms Found.Pnp2742.roundC_same
