/-
  T330 piece 3119. found/Pnp3119 -- H67 route (i), MagU piece MU3c-28b-2: the honest query list of one seed.
  The counter's answer for seed m (Pnp3114 ansH) is the threshold hh <= wcnt (hitZ m (l L + 1) S) (g m), a count over
  the seed words z of g m. For each word z the honest HitL string hQ splits z at m (l L + 1) into s and t and puts them
  into hIn with the pair chain of f on the points (Pnp2676); on it HitL is hitZ at z (hQ_hit, from Pnp3035 hit_eq and a
  hand-proved take/drop split). So the number of yes-answers on the list hQs of all words is the counter's count
  (popc_hQs), and the program threshold of Pnp3117 on this list is the decider's answer ansH for every seed m < M
  (thrQ_ansH).
    * tdrop, len_tk, hQ, hQ_hit, hQs, popc_hQs, thrQ_ansH.
  CIC dependence: none.
-/
import found.Pnp3117
import found.Pnp3114
namespace Found.Pnp3119
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf304 (popc)
open Found.Pnp614 (cList)
open Found.Pnp2676 (HitL hIn)
open Found.Pnp3037 (mapB)
open Found.Pnp2591 (wcnt)
open Found.Pnp2644 (hitZ)

theorem tdrop : forall (k : Nat) (z : List Bool), List.take k z ++ List.drop k z = z
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: z => congrArg (List.cons a) (tdrop k z)

theorem len_tk : forall (k : Nat) (z : List Bool), k <= z.length -> (List.take k z).length = k
  | 0, _, _ => rfl
  | k + 1, [], h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, _ :: z, h => congrArg Nat.succ (len_tk k z (Nat.le_of_succ_le_succ h))

/-- the honest HitL string of the word z. -/
def hQ (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (z : List Bool) : List Bool :=
  hIn l L n m (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
    (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z)

theorem hQ_hit (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (z : List Bool)
    (hz : m * (l * L + 1) <= z.length) :
    HitL (hQ n L l m f q z) = hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) z := by
  unfold hQ
  rw [Found.Pnp3035.hit_eq n L l m f q _ _ (len_tk _ z hz), tdrop]

/-- the honest strings of all words. -/
def hQs (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    List (List Bool) -> List (List Bool)
  | [] => []
  | z :: ws => hQ n L l m f q z :: hQs n L l m f q ws

theorem popc_cons (b : Bool) (l : List Bool) : popc (b :: l) = cond b 1 0 + popc l := by
  cases b with
  | false => exact (Nat.zero_add (popc l)).symm
  | true => exact Nat.add_comm (popc l) 1

/-- **the yes-count of the honest list is the counter's count.** -/
theorem popc_hQs (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    forall ws : List (List Bool), (forall z, List.Mem z ws -> m * (l * L + 1) <= z.length) ->
    popc (mapB HitL (hQs n L l m f q ws)) =
      wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) ws
  | [], _ => rfl
  | z :: ws, hw => by
    show popc (HitL (hQ n L l m f q z) :: mapB HitL (hQs n L l m f q ws)) =
      cond (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) z) 1 0 +
        wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) ws
    rw [popc_cons, hQ_hit n L l m f q z (hw z (List.Mem.head ws)),
      popc_hQs n L l m f q ws (fun z' hz' => hw z' (List.Mem.tail z hz'))]

/-- **the program threshold on the honest list is the decider's answer** (seed m < M). -/
theorem thrQ_ansH (n L l M hh m : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool))
    (ps : List (List Bool)) (y : List Bool) (qs : List Bool -> List Bool) (hhF : List Bool -> Nat) (w c : List Bool)
    (hm : m + 1 <= M) (hg : forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (hq : qs w = enc c (enc (cList (fun x => x) (hQs n L l m f (ps, y) (g m))) [])) (hh' : hhF w = hh) :
    Found.Pnp3117.thrQ qs hhF w = Found.Pnp3114.ansH n L l M hh f g ps y m := by
  rw [Found.Pnp3117.thrQ_val qs hhF w c _ hq, popc_hQs n L l m f (ps, y) (g m) hg, hh']
  unfold Found.Pnp3114.ansH
  rw [Nat.ble_eq_true_of_le hm]
  rfl

end Found.Pnp3119

#print axioms Found.Pnp3119.tdrop
#print axioms Found.Pnp3119.len_tk
#print axioms Found.Pnp3119.hQ_hit
#print axioms Found.Pnp3119.popc_cons
#print axioms Found.Pnp3119.popc_hQs
#print axioms Found.Pnp3119.thrQ_ansH
