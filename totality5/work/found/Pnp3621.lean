/-
  T330 piece 3621. found/Pnp3621 -- H67 route (i), step 8f-8a (path P6, wrapping as MagU): the no instances give the
  decider's no-circuit hypotheses.
  A table in NEx K of the form srcF k f has lg = k (nex_lg). If some circuit with at most (k+1)^K gates agreed with f
  at every point, its table would be srcF k f, which NEx K excludes; agreement on a finite list is decided pointwise
  (Pnp2851.agree_or), so such a circuit errs at an explicit point (nex_diff). With k = n + 1 this gives both hypotheses
  of the no direction of the seedless decider (Sn3576.dec_linNo): every circuit with at most B gates (hno_of) and every
  good vote circuit of size at most L (hno2_of) errs somewhere, whenever B, L <= (n+2)^K.
    * map_cg, mapL_map, nex_lg, nex_diff, hno_of, hno2_of.
  CIC dependence: none.
-/
import found.Pnp2855
import found.Pnp2851
import found.Pnp2951
import found.Pnp3463
import found.Pnp3517
namespace Found.Pnp3621
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC tabN)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2855 (NEx)
open Found.Pnp3455 (srcF)

theorem map_cg (f g : List Bool -> Bool) : forall P : List (List Bool), (forall y, List.Mem y P -> f y = g y) -> P.map f = P.map g
  | [], _ => rfl
  | y :: P, h => by
    show f y :: P.map f = g y :: P.map g
    rw [h y (List.Mem.head _), map_cg f g P (fun z hz => h z (List.Mem.tail _ hz))]

theorem mapL_map (f : List Bool -> Bool) : forall P : List (List Bool), Found.Pnp2512.mapL f P = P.map f
  | [] => rfl
  | y :: P => congrArg (List.cons (f y)) (mapL_map f P)

/-- **a table of NEx of the form srcF k f has lg = k.** -/
theorem nex_lg (K k : Nat) (f : List Bool -> Bool) (hN : NEx K (srcF k f)) : Found.Pnp2507.lg (srcF k f).length = k := by
  have e := Found.Pnp3463.lg_tab (srcF k f) hN.1
  rw [← e, Found.Pnp3517.len_src]
  exact Found.Pnp3463.lg_pow k

/-- **every circuit of at most (k+1)^K gates errs at some point of a table of NEx K.** -/
theorem nex_diff (K k : Nat) (f : List Bool -> Bool) (hN : NEx K (srcF k f)) (C : List NG) (o : Nat)
    (hs : C.length <= (k + 1) ^ K) (hW : WFC k 0 C) (ho : o < k + C.length) :
    Exists fun y => List.Mem y (allBits k) /\ Not (rdW (runN y C) o = f y) := by
  have hl := nex_lg K k f hN
  have hA := hN.2 C o (by rw [hl]; exact hs) (by rw [hl]; exact hW) (by rw [hl]; exact ho)
  rw [hl] at hA
  cases Found.Pnp2851.agree_or (fun y => rdW (runN y C) o) f (allBits k) with
  | inr hr => exact hr
  | inl ha =>
    apply False.elim (hA _)
    show Found.Pnp2512.mapL (fun x => rdW (runN x C) o) (LibAccRestrict.allBits k) = (allBits k).map f
    rw [Found.Pnp2951.bits_eq, mapL_map]
    exact map_cg _ _ _ ha

/-- **the circuit hypothesis of the no direction.** -/
theorem hno_of (K n : Nat) (f : List Bool -> Bool) (hN : NEx K (srcF (n + 1) f)) (B : Nat) (hB : B <= (n + 1 + 1) ^ K) :
    forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length <= B ->
      Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ f y :=
  fun C o hW ho hs => nex_diff K (n + 1) f hN C o (Nat.le_trans hs hB) hW ho

/-- **the vote hypothesis of the no direction.** -/
theorem hno2_of (K n : Nat) (f : List Bool -> Bool) (hN : NEx K (srcF (n + 1) f)) (L : Nat) (hL : L <= (n + 1 + 1) ^ K) :
    forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y (allBits (n + 1)) /\ votes y V ≠ f y :=
  fun V hV => nex_diff K (n + 1) f hN V.1 V.2 (Nat.le_trans hV.2.2 hL) hV.1 hV.2.1

end Found.Pnp3621

#print axioms Found.Pnp3621.map_cg
#print axioms Found.Pnp3621.mapL_map
#print axioms Found.Pnp3621.nex_lg
#print axioms Found.Pnp3621.nex_diff
#print axioms Found.Pnp3621.hno_of
#print axioms Found.Pnp3621.hno2_of
