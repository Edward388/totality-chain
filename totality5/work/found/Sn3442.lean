/-
  T330 generated piece Sn3442 (gen_seedless.py from found/Nc3442, seedless count of Pnp3613/Pnp3614). found/Sn3442 -- H67 route (i), near-linear decider, step (c4g-14c-6): the state at every round.
  The scan keeps the length of the current point (scan_len). With the table bits bs = (allBits k).map f, the rounds of
  the loop of Pnp3415 for the six-field step stepH6 (Pnp3436) and the update h2 (Pnp3440) work on the pair lists Pseq j:
  Pseq 0 is the start list, and Pseq (j + 1) adds to Pseq j the pair (bpt (Pseq j), f (bpt (Pseq j))), where bpt P is
  the best point of the count scan of Pnp3386 with the context of P, started from the count M + 1 at the first point
  zs k. At every round the state is the start state of that list, with a start count above M (round_state).
    * scan_len, nonempty_tab, bpt, Pseq, round_step, round_state.
  CIC dependence: none.
-/
import found.Sl3440
import found.Sl3439
import found.Sn3415
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3442
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp614 (cList)
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL len_allB)
open Found.Pnp3112 (seedL)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3366 (foldS)
open Found.Pnp3368 (scanP pickA)
open Found.Pnp3384 (nxR)
open Found.Sl3386 (candN)
open Found.Sl3389 (len_nxR)
open Found.Sn3415 (itG)
open Found.Sl3436 (stT stepH6)
open Found.Sl3437 (cand6 fold6 scan6_proj)
open Found.Sl3438 (best_bit)
open Found.Sl3440 (h2 h2_cSP start6 nth0_zs it_len len_zs)
open Found.Pnp625 (zs)

/-- **the scan keeps the length of the current point.** -/
theorem scan_len {X : Type} (pick : X -> X -> X) (cand : List Bool -> Bool -> X) :
    forall (bs : List Bool) (a : X) (y : List Bool), (scanP pick cand nxR (a, y) bs).2.length = y.length
  | [], _, _ => rfl
  | b :: bs, a, y => (scan_len pick cand bs (pick a (cand y b)) (nxR y)).trans (len_nxR y)

theorem nonempty_tab (f : List Bool -> Bool) (k : Nat) : (allBits k).map f ≠ [] := fun h => by
  have h1 := Found.Pnp2549.one_le_pow2 k
  rw [<- len_allB k, <- Found.Pnp3088.map_len f (allBits k), h] at h1
  exact absurd h1 (Nat.not_succ_le_zero 0)

section
variable (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)

/-- the best point of the count scan with the context of P. -/
def bpt (P : List (Prod (List Bool) Bool)) : List Bool :=
  (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), zs k) ((allBits k).map f)).1.2

/-- the pair lists of the rounds. -/
def Pseq (P0 : List (Prod (List Bool) Bool)) : Nat -> List (Prod (List Bool) Bool)
  | 0 => P0
  | j + 1 => Pseq P0 j ++ [(bpt n L l M hh g f k (Pseq P0 j), f (bpt n L l M hh g f k (Pseq P0 j)))]

/-- **one round from a start state.** -/
theorem round_step (P : List (Prod (List Bool) Bool)) (c : Nat) (hc : M + 1 <= c) :
    h2 (false :: foldS stepH6 (stT c [] (zs k) (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])) ((allBits k).map f)) =
      stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
        (cSP n L l hh (P ++ [(bpt n L l M hh g f k P, f (bpt n L l M hh g f k P))]))
        (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []) := by
  have hb := nonempty_tab f k
  have e1 := fold6 n L l hh M g P ((allBits k).map f) c [] [] (zs k)
  rw [start6 n L l M hh g P c hc [] [] (zs k) ((allBits k).map f) hb] at e1
  have hB := best_bit n L l M hh g P f k [] []
  rw [nth0_zs k] at hB
  have hp := congrArg (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.2)
    (scan6_proj n L l M hh g P ((allBits k).map f) ((M + 1, []), []) (zs k))
  have hl := scan_len (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) ((allBits k).map f) ((M + 1, []), []) (zs k)
  rw [e1, hB.1, h2_cSP, hl, len_zs k]
  exact congrArg (fun y : List Bool => stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
    (cSP n L l hh (P ++ [(y, f y)])) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])) hp

/-- **the state at every round.** -/
theorem round_state (P0 : List (Prod (List Bool) Bool)) (c0 : Nat) (hc0 : M + 1 <= c0) :
    forall j : Nat, Exists fun c : Nat => M + 1 <= c /\
      itG stepH6 h2 ((allBits k).map f) j (stT c0 [] (zs k) (cSP n L l hh P0)
        (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])) =
      stT c [] (zs k) (cSP n L l hh (Pseq n L l M hh g f k P0 j)) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])
  | 0 => ⟨c0, hc0, rfl⟩
  | j + 1 => by
    have ⟨c, hc, e⟩ := round_state P0 c0 hc0 j
    refine ⟨(cList (fun x => x) (seedL (itemM L l g) M)).length + 1, Nat.succ_le_succ (it_len _ M), ?_⟩
    show h2 (false :: foldS stepH6 (itG stepH6 h2 ((allBits k).map f) j _) ((allBits k).map f)) = _
    rw [e]
    exact round_step n L l M hh g f k (Pseq n L l M hh g f k P0 j) c hc
end

end Found.Sn3442

#print axioms Found.Sn3442.scan_len
#print axioms Found.Sn3442.nonempty_tab
#print axioms Found.Sn3442.round_step
#print axioms Found.Sn3442.round_state
