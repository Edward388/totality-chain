/-
  T330 piece 1161. found/Pnp1161 -- the levels of the hierarchy grow (route (a)-3: Pnp1089 sig_lift
  gives SigK k inside SigK (k + 1); by induction on the gap every level j lies inside every higher
  level j + d, for the co-levels PiK through the complement, and for DeltaK by both).

  pi_lift, delta_lift: one level up. sig_le, pi_le, delta_le: any number of levels up.
    * pi_lift, delta_lift, sig_le, pi_le, delta_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1089
import found.Pnp1117

namespace Found.Pnp1161

open Found.Pnp914 (SigK)
open Found.Pnp1117 (PiK DeltaK)

theorem pi_lift (k : Nat) (L : List Bool -> Bool) (h : PiK k L) : PiK (k + 1) L :=
  Found.Pnp1089.sig_lift k (fun x => !(L x)) h

theorem delta_lift (k : Nat) (L : List Bool -> Bool) (h : DeltaK k L) : DeltaK (k + 1) L :=
  ⟨Found.Pnp1089.sig_lift k L h.1, pi_lift k L h.2⟩

theorem sig_le (j : Nat) : forall (d : Nat) (L : List Bool -> Bool), SigK j L -> SigK (j + d) L
  | 0, _, h => h
  | d + 1, L, h => Found.Pnp1089.sig_lift (j + d) L (sig_le j d L h)

theorem pi_le (j d : Nat) (L : List Bool -> Bool) (h : PiK j L) : PiK (j + d) L :=
  sig_le j d (fun x => !(L x)) h

theorem delta_le (j d : Nat) (L : List Bool -> Bool) (h : DeltaK j L) : DeltaK (j + d) L :=
  ⟨sig_le j d L h.1, pi_le j d L h.2⟩

end Found.Pnp1161

#print axioms Found.Pnp1161.pi_lift
#print axioms Found.Pnp1161.delta_lift
#print axioms Found.Pnp1161.sig_le
#print axioms Found.Pnp1161.pi_le
#print axioms Found.Pnp1161.delta_le
