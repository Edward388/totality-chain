/-
  T330 piece 3379. found/Pnp3379 -- H67 route (i), near-linear decider, step (c4d): a candidate's count by one program.
  The seed items of the decider are fixed for all rounds: item m is sI (tr m) (tr (m (l L + 1))) (cList (g m)), and the
  items for m < M form the list seedL itemM M of Pnp3112. The shared context cSP holds the threshold and the parts of
  ctxP of Pnp3374 that do not depend on m, among them the pair list P. Glued together, item m is exactly the small input
  of ansP at m (item_val), so the yes-count of the items is cntB (ansP ...) M (cnt_items), and the program cnt2 of
  Pnp3377 outputs it in unary under NPinP (a theorem hypothesis, never an axiom) on these inputs (cnt2_key, rm_key).
  Only the pair list P changes from candidate to candidate.
    * itemM, cSP, item_val, popc_cntL, cnt_items, mem_snoc, items_shape, cnt2_key, rm_key.
  CIC dependence: none.
-/
import found.Pnp3377
import found.Pnp3112
namespace Found.Pnp3379
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf304 (popc)
open Found.Pnp3037 (mapB)
open Found.Pnp3117 (thrQ)
open Found.Pnp3122 (ctx)
open Found.Pnp3374 (qsS hhS ctxP ans_thrS)
open Found.Pnp3377 (cS sI bld2 bld2_val cnt2 cnt2_val rm_cnt2)
open Found.Pnp3112 (seedL mapB_app cntL_seed)
open Found.Pnp3030 (cntL)
open Found.Pnp2646 (cntB)

/-- the seed item m. -/
def itemM (L l : Nat) (g : Nat -> List (List Bool)) (m : Nat) : List Bool :=
  sI (tr m) (tr (m * (l * L + 1))) (cList (fun x => x) (g m))

/-- the shared context of a candidate with pair list P. -/
def cSP (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) : List Bool :=
  cS hh (tr (l * L)) (tr l) (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (Found.Pnp2629.pchain P))))
    (false :: Found.Pnp2654.zs (l * L))

theorem item_val (n L l hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (m : Nat) :
    bld2 (enc (cSP n L l hh P) (enc (itemM L l g m) [])) =
      enc (tr hh) (enc (ctxP n L l m P) (enc (cList (fun x => x) (g m)) [])) :=
  bld2_val _ _ _ _ _ _ _ _

theorem popc_cntL : forall l : List Bool, popc l = cntL l
  | [] => rfl
  | false :: l => (popc_cntL l).trans (Nat.zero_add _).symm
  | true :: l => (congrArg Nat.succ (popc_cntL l)).trans (Nat.add_comm _ 1)

/-- **the yes-count of the seed items is the candidate's count.** -/
theorem cnt_items (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (k : Nat)
    (hk : k <= M) :
    popc (mapB (fun x => thrQ qsS hhS (bld2 (enc (cSP n L l hh P) (enc x [])))) (seedL (itemM L l g) k)) =
      cntB (Found.Pnp3370.ansP n L l M hh g P) k := by
  rw [popc_cntL, cntL_seed]
  exact Found.Pnp2685.cntB_congr _ _ k (fun m hm => by
    show thrQ qsS hhS (bld2 (enc (cSP n L l hh P) (enc (itemM L l g m) []))) = _
    rw [item_val]
    exact (ans_thrS n L l M hh g P m (Nat.le_trans hm hk)).symm)

theorem mem_snoc {X : Type} (a x : X) : forall l : List X, List.Mem x (l ++ [a]) -> Or (List.Mem x l) (x = a)
  | [], h => by
    cases h with
    | head => exact Or.inr rfl
    | tail _ h' => cases h'
  | b :: l, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_snoc a x l h' with
      | inl h2 => exact Or.inl (List.Mem.tail _ h2)
      | inr e => exact Or.inr e

theorem items_shape (L l : Nat) (g : Nat -> List (List Bool)) : forall (k : Nat) (x : List Bool),
    List.Mem x (seedL (itemM L l g) k) -> Exists fun m : Nat => Exists fun K : Nat => Exists fun ws : List (List Bool) =>
      x = sI (tr m) (tr K) (cList (fun y => y) ws)
  | 0, _, h => by cases h
  | k + 1, x, h =>
    match mem_snoc (itemM L l g k) x (seedL (itemM L l g) k) h with
    | Or.inl h2 => items_shape L l g k x h2
    | Or.inr e => ⟨k, k * (l * L + 1), g k, e⟩

/-- **the program cnt2 outputs the candidate's count in unary.** -/
theorem cnt2_key (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) :
    cnt2 (enc (cSP n L l hh P) (enc (cList (fun y => y) (seedL (itemM L l g) M)) [])) =
      tr (cntB (Found.Pnp3370.ansP n L l M hh g P) M) := by
  unfold cSP
  rw [cnt2_val]
  exact congrArg tr (cnt_items n L l M hh g P M (Nat.le_refl M))

theorem rm_key (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) :
    Found.Pnp1001.RM Found.Pnp3377.DE2 Found.Pnp3377.Cc2 Found.Pnp3377.hE2 (.c 1)
      (enc (cSP n L l hh P) (enc (cList (fun y => y) (seedL (itemM L l g) M)) [])) :=
  rm_cnt2 hh _ _ _ _ _ (items_shape L l g M)

end Found.Pnp3379

#print axioms Found.Pnp3379.item_val
#print axioms Found.Pnp3379.popc_cntL
#print axioms Found.Pnp3379.cnt_items
#print axioms Found.Pnp3379.mem_snoc
#print axioms Found.Pnp3379.items_shape
#print axioms Found.Pnp3379.cnt2_key
#print axioms Found.Pnp3379.rm_key
