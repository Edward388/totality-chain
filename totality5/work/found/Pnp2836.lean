/-
  T330 piece 2836. found/Pnp2836 -- H67 path (i), piece K6f-23f6e2: the search bits and the size of the point scan.
  m steps of the search circuit srC (Pnp2765) append exactly m bit wires (len_srC), so the full search has L bit wires.
  A point test costs its question wires |ptE y ws| = 2|y| + |ws| + 2, one false wire, the evaluator circuit Ce and four
  xor gates; so when every point has length k the scan scS (Pnp2773) of the point list pts costs exactly
  |pts| (2k + |ws| + 2 + 1 + |Ce| + 4) (scS_eq). With ws the L search bits this is the scan term of full_size (Pnp2833).
    * len_srC, len_ptE, scS_eq.
  CIC dependence: none.
-/
import found.Pnp2835
namespace Found.Pnp2836
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)

theorem len_srC (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat) : forall (m : Nat) (ws : List Nat) (C1 : Circ),
    (Found.Pnp2765.srC n L EQ Ch o m ws C1).2.length = ws.length + m
  | 0, _, _ => rfl
  | m + 1, ws, C1 => by
    show (Found.Pnp2765.srC n L EQ Ch o m (ws ++ [_]) _).2.length = ws.length + (m + 1)
    rw [len_srC n L EQ Ch o m, Found.Pnp2726.len_app1, Nat.add_assoc, Nat.add_comm 1 m]

theorem len_ptE (y : List Bool) (ws : List Nat) : (Found.Pnp2767.ptE y ws).length = y.length + y.length + (ws.length + 2) := by
  unfold Found.Pnp2767.ptE
  rw [Found.Pnp2724.len_encF, Found.Pnp2724.len_cstF, Found.Pnp2765.len_rdF]

theorem ar6 (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- **The scan costs the same for every point of length k.** -/
theorem scS_eq (ws : List Nat) (Ce : Circ) (k : Nat) : forall pts : List (List Bool), (forall y, List.Mem y pts -> y.length = k) ->
    Found.Pnp2773.scS ws Ce pts = pts.length * (k + k + (ws.length + 2) + 1 + sizeC Ce + 4)
  | [], _ => (Nat.zero_mul _).symm
  | y :: ys, h => by
    show (Found.Pnp2767.ptE y ws).length + 1 + sizeC Ce + 4 + Found.Pnp2773.scS ws Ce ys = (ys.length + 1) * _
    rw [len_ptE, h y (.head _), scS_eq ws Ce k ys (fun z hz => h z (.tail _ hz)), Nat.succ_mul, ar6]

end Found.Pnp2836

#print axioms Found.Pnp2836.len_srC
#print axioms Found.Pnp2836.len_ptE
#print axioms Found.Pnp2836.ar6
#print axioms Found.Pnp2836.scS_eq
