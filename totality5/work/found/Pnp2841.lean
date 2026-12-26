/-
  T330 piece 2841. found/Pnp2841 -- H67 path (i), piece K6f-23f6e5: one bound for the whole final circuit.
  Put the pieces into full_size (Pnp2833): the context of the search has length qlen n t0 (Pnp2736.len_QV with t0
  records of n + 1 wires), the search has L bit wires (Pnp2836.len_srC), the scan costs |pts| (2(n+1) + L + 2 + 1 + |Ce| + 4)
  (Pnp2836.scS_eq), the fill outputs cost |pts|(n+1) + (n+1) + 3|pts| + 1 (Pnp2838.fill_out_size) and the final query has
  length pLen n L (qlen n (t0 + 1)) (Pnp2840.final_len). So with bounds SR, SH, SE, SD on the rounds and the circuits
  Ch, Ce, Cd, the final circuit has size at most
    SR + L (pLen n L (qlen n t0) + 1 + SH + 1) + |pts| (2(n+1) + L + 2 + 1 + SE + 4)
       + (|pts| (n+1) + (n+1) + 3 |pts| + 1) + (pLen n L (qlen n (t0+1)) + 1) + SD     (full_le).
    * full_le.
  CIC dependence: none.
-/
import found.Pnp2840
namespace Found.Pnp2841
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (QF)

/-- **The final circuit is bounded by its parts.** -/
theorem full_le (n L base t0 : Nat) (R1 : Circ) (R2 : List (Prod (List Nat) Nat))
    (hR2 : forall p, List.Mem p R2 -> p.1.length = n + 1) (hlen : R2.length = t0)
    (pts : List (List Bool)) (d : List Bool) (hd : d.length = n + 1) (hk : forall y, List.Mem y pts -> y.length = n + 1)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) (Cd : Circ) (SR SH SE SD : Nat)
    (hR : sizeC R1 ≤ SR) (hH : sizeC Ch ≤ SH) (hE : sizeC Ce ≤ SE) (hD : sizeC Cd ≤ SD) :
    sizeC (Found.Pnp2797.fullR n L base R1 R2 pts d Ch o Ce oe Cd) ≤
      (SR + L * (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n t0) + 1 + SH + 1) +
        pts.length * ((n + 1) + (n + 1) + (L + 2) + 1 + SE + 4)) +
      ((pts.length * (n + 1) + (n + 1)) + (3 * pts.length + 1)) +
      (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n (t0 + 1)) + 1) + SD := by
  rw [Found.Pnp2833.full_size, Found.Pnp2838.fill_out_size n L base R1 _ pts d (n + 1) hd hk Ch o Ce oe,
    Found.Pnp2840.final_len n L base R1 R2 hR2 pts d hd hk Ch o Ce oe, hlen,
    Found.Pnp2836.scS_eq _ Ce (n + 1) pts hk, Found.Pnp2836.len_srC, Found.Pnp2736.len_QV n R2 hR2, hlen]
  have hz : ([] : List Nat).length + L = L := Nat.zero_add L
  rw [hz]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hR ?_) ?_) (Nat.le_refl _)) (Nat.le_refl _)) hD
  · exact Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.add_le_add_left hH _) 1)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hE _) 4)

end Found.Pnp2841

#print axioms Found.Pnp2841.full_le
