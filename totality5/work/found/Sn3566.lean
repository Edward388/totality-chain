/-
  T330 generated piece Sn3566 (gen_seedless.py from found/Nc3566, seedless count of Pnp3613/Pnp3614). found/Sn3566 -- H67 route (i), step 8f-5c-3: the decider's output after N rounds.
  From the loop start v0F with the pair list pairsOf f ps0, N rounds of stepH6 end in a round state whose pair list is
  pairsOf f (iterP rnd N ps0), with rnd the gap argument's round step amin (ctrH n L l M c hh f g ps) d (allBits k)
  and whose current point is zs k (round_end, from round_state of Pnp3442 and pseq_iter of Pnp3546). So the output of
  the final phase is the PrefL bit of the gap argument's final query after N rounds (out_dec, by out_rev of Pnp3565).
    * round_end, out_dec.
  CIC dependence: none.
-/
import found.Sn3565
import found.Sn3546
import found.Sl3585
import found.Sn3442
import found.Pnp3614
namespace Found.Sn3566
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp20 (revApp)
open Found.Pnp8 (allBits)
open Found.Pnp614 (cList)
open Found.Pnp3112 (seedL)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3366 (foldS)
open Found.Sn3415 (itG)
open Found.Sl3436 (stT stepH6)
open Found.Sl3440 (h2)
open Found.Sn3455 (srcF v0F IcF)
open Found.Pnp2673 (pairsOf)
open Found.Pnp2638 (iterP)
open Found.Sl3562 (hPf)
open Found.Sn3565 (hOq)

/-- **the round state after N rounds.** -/
theorem round_end (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (ps0 : List (List Bool)) (N : Nat) :
    Exists fun c' : Nat => itG stepH6 h2 (srcF k f) N (v0F n L l M hh g k (pairsOf f ps0)) =
      stT c' [] (Found.Pnp625.zs k)
        (cSP n L l hh (pairsOf f (iterP (fun ps => Found.Pnp2636.amin (Found.Pnp3613.ctrHg n L l M c hh f g ps) d (allBits k)) N ps0)))
        (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []) :=
  match Found.Sn3442.round_state n L l M hh g f k (pairsOf f ps0) (IcF L l M g + 1)
      (Nat.succ_le_succ (Found.Sl3440.it_len _ M)) N with
  | ⟨c', _, e⟩ => ⟨c', by
      rw [<- Found.Sn3546.pseq_iter n L l M c hh g f k d hg ps0 N]
      exact e⟩

/-- **the decider's output bit after N rounds.** -/
theorem out_dec (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (ps0 : List (List Bool)) (N : Nat) :
    revApp (hOq d (false :: foldS (Found.Sl3557.hFs d)
        (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f ps0))))
        (srcF d.length f))) [] =
      [Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f
        (iterP (fun ps => Found.Pnp2636.amin (Found.Pnp3613.ctrHg n L l M c hh f g ps) d (allBits d.length)) N ps0 ++
          [Found.Pnp2640.firstD f (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (iterP (fun ps => Found.Pnp2636.amin (Found.Pnp3613.ctrHg n L l M c hh f g ps) d (allBits d.length)) N ps0)) L []))
            d (allBits d.length)])) [] L)] :=
  match round_end n L l M c hh g f d.length d hg ps0 N with
  | ⟨c', e⟩ => by
    rw [e]
    exact Found.Sn3565.out_rev d c' [] _ (enc [] []) n L l hh f _

end Found.Sn3566

#print axioms Found.Sn3566.round_end
#print axioms Found.Sn3566.out_dec
