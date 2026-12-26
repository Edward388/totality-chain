/-
  T330 piece 2801. found/Pnp2801 -- H67 path (i), piece K6f-21l: the size of the whole circuit above the rounds.
  The final query input pInF n L EQ [] L has no gates when EQ has none (Z_pInF0), so by qGad_size the final query adds
  |E| + 1 plus the size of the PrefL circuit. The appended fill gates cost their gates plus one each
  (size_list: sizeC l = gS l + |l|); the value formula selF over the variable selectors has 3 gates per point
  (gates_selF). Altogether (fullR_size)
    sizeC fullR = sizeC (fillH).1 + (gS FF + |FF|) + (gatesV vF + 1) + (|E| + 1) + sizeC Cd,
  with fillH_size (Pnp2777) for the first term, gS_firstF (Pnp2773) for gS FF, and gates_selF for vF.
    * Z_pInF0, size_list, gates_selF, fullR_size.
  CIC dependence: none.
-/
import found.Pnp2800
namespace Found.Pnp2801
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V Z QF)
open Found.Pnp2764 (pInF rdF)
open Found.Pnp2789 (addR recR)

theorem Z_pInF0 (n L m : Nat) (EQ : List V) (hEQ : Z EQ) : Z (pInF n L EQ [] m) := by
  unfold pInF
  apply Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_trF m)
  apply Found.Pnp2696.Z_encF
  · exact Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_trF (n + 1)) (Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_trF L) hEQ)
  · exact Found.Pnp2696.Z_encF _ _ (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem size_list : forall l : List V, sizeC l = Found.Pnp2699.gS l + l.length
  | [] => rfl
  | f :: l => by
    show gatesV f + 1 + sizeC l = gatesV f + Found.Pnp2699.gS l + (l.length + 1)
    rw [size_list l]
    generalize gatesV f = a
    generalize Found.Pnp2699.gS l = b
    generalize l.length = c
    lib_nat

theorem gates_selF (base : Nat) (d : List Bool) : forall (ws : List Nat) (ys : List (List Bool)), ws.length = ys.length ->
    gatesV (Found.Pnp2787.selF (Found.Pnp2781.tbF base d) (Found.Pnp2781.tbF base) (rdF ws) ys) = 3 * ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | w :: ws, y :: ys, h => by
    show 0 + 0 + 1 + (0 + gatesV (Found.Pnp2787.selF (Found.Pnp2781.tbF base d) (Found.Pnp2781.tbF base) (rdF ws) ys) + 1) + 1 =
      3 * (ys.length + 1)
    rw [gates_selF base d ws ys (Nat.succ.inj h)]
    generalize ys.length = k
    lib_nat

/-- **The size of the whole circuit above the fill circuit.** -/
theorem fullR_size (n L base : Nat) (R1 : Circ) (R2 : List (Prod (List Nat) Nat)) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) (Cd : Circ) :
    sizeC (Found.Pnp2797.fullR n L base R1 R2 pts d Ch o Ce oe Cd) =
      sizeC (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1 +
      sizeC ((Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2 ++
        [Found.Pnp2787.fillHV n L base R1 (QF (R2.map Found.Pnp2735.prV)) pts d Ch o Ce oe]) +
      ((pInF n L (QF ((R2 ++ [recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1
        (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L).length + 1) +
      sizeC Cd := by
  unfold Found.Pnp2797.fullR Found.Pnp2791.decC
  rw [Found.Pnp2697.qGad_size _ _ Cd (Z_pInF0 n L L _ (Found.Pnp2735.Z_QV _))]
  unfold addR
  rw [Found.Pnp2693.size_app]

end Found.Pnp2801

#print axioms Found.Pnp2801.Z_pInF0
#print axioms Found.Pnp2801.size_list
#print axioms Found.Pnp2801.gates_selF
#print axioms Found.Pnp2801.fullR_size
