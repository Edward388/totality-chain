/-
  T330 piece 3370. found/Pnp3370 -- H67 route (i), near-linear decider, step (c2): a candidate's answers read only the
  table values at the chosen points and at the candidate.
  The decider's answer for seed m at the chosen points ps and the candidate y (ansH of Pnp3114) is a threshold over the
  seed words of the HitL answers on the honest strings hQ (Pnp3119), and hQ reads f only through the pair list
  pairsOf f (ps ++ [y]) = pairsOf f ps ++ [(y, f y)] (pairs_snoc). So with hQP, the same string built from a given pair
  list P, and ansP, the same threshold on hQP, the answer is ansP at P = pairsOf f ps ++ [(y, f y)] (ans_local). A round
  scan therefore needs, besides the seeds, only the pairs of the chosen points (kept in the state) and the table bit of
  the candidate (read by the scan).
    * pairs_snoc, hQP, hQ_P, hQsP, hQs_P, ansP, ans_local.
  CIC dependence: none.
-/
import found.Pnp3119
namespace Found.Pnp3370
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf304 (popc)
open Found.Pnp2676 (HitL hIn)
open Found.Pnp3037 (mapB)
open Found.Pnp2673 (pairsOf)

theorem pairs_snoc (f : List Bool -> Bool) (y : List Bool) : forall ps : List (List Bool),
    pairsOf f (ps ++ [y]) = pairsOf f ps ++ [(y, f y)]
  | [] => rfl
  | p :: ps => congrArg (List.cons (p, f p)) (pairs_snoc f y ps)

/-- the honest string from a pair list. -/
def hQP (n L l m : Nat) (P : List (Prod (List Bool) Bool)) (z : List Bool) : List Bool :=
  hIn l L n m (enc (tr P.length) (Found.Pnp2629.pchain P))
    (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z)

theorem hQ_P (n L l m : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (y z : List Bool) :
    Found.Pnp3119.hQ n L l m f (ps, y) z = hQP n L l m (pairsOf f ps ++ [(y, f y)]) z := by
  show hIn l L n m (enc (tr (pairsOf f (ps ++ [y])).length) (Found.Pnp2629.pchain (pairsOf f (ps ++ [y]))))
    (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z) = _
  rw [pairs_snoc]
  rfl

/-- the honest strings of a word list from a pair list. -/
def hQsP (n L l m : Nat) (P : List (Prod (List Bool) Bool)) : List (List Bool) -> List (List Bool)
  | [] => []
  | z :: ws => hQP n L l m P z :: hQsP n L l m P ws

theorem hQs_P (n L l m : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (y : List Bool) :
    forall ws : List (List Bool),
      Found.Pnp3119.hQs n L l m f (ps, y) ws = hQsP n L l m (pairsOf f ps ++ [(y, f y)]) ws
  | [] => rfl
  | z :: ws => by
    show Found.Pnp3119.hQ n L l m f (ps, y) z :: Found.Pnp3119.hQs n L l m f (ps, y) ws = _
    rw [hQ_P, hQs_P n L l m f ps y ws]
    rfl

/-- the threshold answer from a pair list. -/
def ansP (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (m : Nat) : Bool :=
  cond (Nat.ble (m + 1) M) (Nat.ble hh (popc (mapB HitL (hQsP n L l m P (g m))))) false

/-- **a candidate's answer reads the table only at the chosen points and at the candidate.** -/
theorem ans_local (n L l M hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (y : List Bool) (m : Nat) (hg : forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) :
    Found.Pnp3114.ansH n L l M hh f g ps y m = ansP n L l M hh g (pairsOf f ps ++ [(y, f y)]) m := by
  unfold Found.Pnp3114.ansH ansP
  rw [<- Found.Pnp3119.popc_hQs n L l m f (ps, y) (g m) hg, hQs_P]

end Found.Pnp3370

#print axioms Found.Pnp3370.pairs_snoc
#print axioms Found.Pnp3370.hQ_P
#print axioms Found.Pnp3370.hQs_P
#print axioms Found.Pnp3370.ans_local
