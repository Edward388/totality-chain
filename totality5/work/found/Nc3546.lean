/-
  T330 generated piece Nc3546 (gen_noclock.py from found/Pnp3546, blocks with no clock of Pnp3585). found/Nc3546 -- H67 route (i), step 8f-5a: the decider's rounds are the rounds of the gap argument.
  The decider's pair lists Pseq (Pnp3442) add, each round, the best point bpt of the count scan with its table bit. The
  gap argument (gap_noU, Pnp2810) uses the point lists iterP of the rounds that add amin of ctrH over all k-bit points.
  round_scanN (Pnp3387) says that this amin is the best point of the count scan on the pair list pairsOf f ps, and the
  scan of bpt starts at zs k = the first point (nth0_zs). So by induction on the rounds, Pseq on the pairs of ps0 is the
  pair list of the iterP point list (pseq_iter); iterP adds its new point at the end (iterP_last).
    * iterP_last, pseq_iter (map_snoc of Mot108).
  CIC dependence: none.
-/
import found.Nc3442
import found.Pnp3387
import found.Mot108
import found.Pnp3585
namespace Found.Nc3546
set_option autoImplicit false
open Found.Pnp2673 (pairsOf)
open Found.Pnp2638 (iterP)
open Found.Pnp8 (allBits)

theorem iterP_last {X : Type} (step : List X -> X) : forall (t : Nat) (ps : List X),
    iterP step (t + 1) ps = iterP step t ps ++ [step (iterP step t ps)]
  | 0, _ => rfl
  | t + 1, ps => iterP_last step t (ps ++ [step ps])

/-- **the decider's pair lists are the pair lists of the gap argument's rounds.** -/
theorem pseq_iter (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (ps0 : List (List Bool)) :
    forall j : Nat, Found.Nc3442.Pseq n L l M hh g f k (pairsOf f ps0) j =
      pairsOf f (iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d (allBits k)) j ps0)
  | 0 => rfl
  | j + 1 => by
    have ih := pseq_iter n L l M c hh g f k d hg ps0 j
    have hb : Found.Nc3442.bpt n L l M hh g f k
        (pairsOf f (iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d (allBits k)) j ps0)) =
        Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g
          (iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d (allBits k)) j ps0)) d (allBits k) := by
      rw [Found.Pnp3387.round_scanN n L l M c hh f g _ k d hg, Found.Pnp3440.nth0_zs k]
      rfl
    show Found.Nc3442.Pseq n L l M hh g f k (pairsOf f ps0) j ++
        [(Found.Nc3442.bpt n L l M hh g f k (Found.Nc3442.Pseq n L l M hh g f k (pairsOf f ps0) j),
          f (Found.Nc3442.bpt n L l M hh g f k (Found.Nc3442.Pseq n L l M hh g f k (pairsOf f ps0) j)))] = _
    rw [ih, hb, iterP_last]
    exact (Found.Mot108.map_snoc (fun y => (y, f y)) _ _).symm

end Found.Nc3546

#print axioms Found.Nc3546.iterP_last
#print axioms Found.Nc3546.pseq_iter
