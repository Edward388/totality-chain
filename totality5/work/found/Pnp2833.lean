/-
  T330 piece 2833. found/Pnp2833 -- H67 path (i), piece K6f-23f6d: the size of the whole circuit above the rounds, in
  one formula.
  fullR_size (Pnp2801) gives the size of the final circuit as the size of the fill circuit plus the fill outputs, the
  value formula, the final query wires and the PrefL circuit Cd. fillH_size (Pnp2777) gives the fill circuit as the
  round circuit R1, plus L copies of a search step (the query wires, a false wire, the PrefL circuit Ch and a negation),
  plus the point scan scS. Put together (full_size): the size of the final circuit is the size of the rounds plus
  L (pLen n L |EQ| + 1 + |Ch| + 1) + scS + the fill outputs + the final query + |Cd|.
    * gates_tbF, full_size.
  CIC dependence: none.
-/
import found.Pnp2832
namespace Found.Pnp2833
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2658 (seeds_fn round_stepB)
open Found.Pnp2660 (small_of)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)
open Found.Pnp2663 (SxG)
open Found.Pnp2665 (CdW RW)
open Found.Pnp2806 (QP qbL)
open Found.Pnp2807 (CdB)
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2655 (pairsW)
open Found.Pnp2753 (selG)
open Found.Pnp2806 (qbL)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V Z QF)
open Found.Pnp2764 (pInF rdF)
open Found.Pnp2789 (addR recR)
open Found.Pnp679 (Circ sizeC)

theorem gates_tbF (base : Nat) (y : List Bool) : Found.Pnp314.gatesV (Found.Pnp2781.tbF base y) = 0 := rfl

/-- **The size of the final circuit, in terms of the rounds and the fill.** -/
theorem full_size (n L base : Nat) (R1 : Circ) (R2 : List (Prod (List Nat) Nat)) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) (Cd : Circ) :
    sizeC (Found.Pnp2797.fullR n L base R1 R2 pts d Ch o Ce oe Cd) =
      (sizeC R1 + L * (Found.Pnp2763.pLen n L (QF (R2.map Found.Pnp2735.prV)).length + 1 + sizeC Ch + 1) +
        Found.Pnp2773.scS (Found.Pnp2765.srC n L (QF (R2.map Found.Pnp2735.prV)) Ch o L [] R1).2 Ce pts) +
      sizeC ((Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2 ++ [Found.Pnp2787.fillHV n L base R1 (QF (R2.map Found.Pnp2735.prV)) pts d Ch o Ce oe]) +
      ((pInF n L (QF ((R2 ++ [recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1 (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L).length + 1) +
      sizeC Cd := by
  rw [Found.Pnp2801.fullR_size n L base R1 R2 pts d Ch o Ce oe Cd,
    Found.Pnp2777.fillH_size n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2735.Z_QV R2) (Found.Pnp2781.tbF base) (gates_tbF base) pts d Ch o Ce oe]

end Found.Pnp2833

#print axioms Found.Pnp2833.gates_tbF
#print axioms Found.Pnp2833.full_size
