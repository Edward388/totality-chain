/-
  T330 piece 2632. found/Pnp2632 -- H67 path (i), piece K4b-1e: soundness of SMg against the counting set.
  Take the hypotheses of no_agree (Pnp2621): f has no small well-formed circuit on the points pts, and E^t times the
  number of well-formed circuits of size s on n + 1 inputs is below (E+1)^t. Then some ys, at most t points of pts,
  make SMg false on the pairs (y, f y) for every description length L with L + 3 <= s (sm_no). Proof: if SMg were true,
  sm_gates (Pnp2630) gives a gate list of length L right on every pair; wfc_fix (Pnp2627) turns it into a well-formed
  circuit of size L + 3 <= s with the same outputs on inputs of length n + 1, contradicting the choice of ys.
    * pairsOf, len_pairsOf, mem_pairsOf, sm_no.
  CIC dependence: none.
-/
import found.Pnp2630
import found.Pnp2627
namespace Found.Pnp2632
set_option autoImplicit false
open Found.Pnp2512 (NG WFC runN)
open Found.Pnp679 (rdW)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2630 (SMg smIn sm_gates)

def pairsOf (f : List Bool -> Bool) : List (List Bool) -> List (Prod (List Bool) Bool)
  | [] => []
  | y :: ys => (y, f y) :: pairsOf f ys

theorem len_pairsOf (f : List Bool -> Bool) : forall ys : List (List Bool), (pairsOf f ys).length = ys.length
  | [] => rfl
  | _ :: ys => congrArg (fun q => q + 1) (len_pairsOf f ys)

theorem mem_pairsOf (f : List Bool -> Bool) : forall (ys : List (List Bool)) (y : List Bool), List.Mem y ys ->
    List.Mem (y, f y) (pairsOf f ys)
  | _ :: _, _, .head _ => .head _
  | _ :: ys, y, .tail _ h => .tail _ (mem_pairsOf f ys y h)

/-- **SMg is false on the pairs of the counting set, for every L with L + 3 <= s.** -/
theorem sm_no (n s k h E t : Nat) (f : List Bool -> Bool) (pts : List (List Bool))
    (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (ht : E ^ t * ((s + 1) * ((n + 1 + s + 1) ^ (2 * s) * (n + 1 + s))) < (E + 1) ^ t) :
    Exists fun ys : List (List Bool) => ys.length ≤ t /\ (forall y, List.Mem y ys -> List.Mem y pts) /\
      forall L, L + 3 ≤ s -> SMg (smIn L (pairsOf f ys)) = false := by
  obtain ⟨ys, hl, hm, hw⟩ := Found.Pnp2621.no_agree n s k h E t f pts hpts hkh hN hno ht
  refine ⟨ys, hl, hm, fun L hL => ?_⟩
  cases hs : SMg (smIn L (pairsOf f ys)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨w, hwl, hok⟩ := sm_gates L _ hs
    let C := Found.Pnp2623.gl L (Found.Pnp238.readUn w).2
    obtain ⟨C', o', hwf, ho', hlen, hsame⟩ := Found.Pnp2627.wfc_fix (n + 1) (Nat.succ_pos n) C (Found.Pnp238.readUn w).1
    have hCl : C'.length ≤ s := by
      rw [hlen, Found.Pnp2623.len_gl]; exact hL
    obtain ⟨y, hy, hne⟩ := hw (C', o') ⟨hwf, ho', hCl⟩
    apply hne
    show rdW (runN y C') o' = f y
    rw [hsame y (hpts y (hm y hy))]
    exact hok (y, f y) (mem_pairsOf f ys y hy)

end Found.Pnp2632

#print axioms Found.Pnp2632.len_pairsOf
#print axioms Found.Pnp2632.mem_pairsOf
#print axioms Found.Pnp2632.sm_no
