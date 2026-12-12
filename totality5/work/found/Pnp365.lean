/-
  T330 piece 365. found/Pnp365 -- the code map is injective on restrictions over n variables
  (route W, algorithmic side: twenty-eighth piece toward satisfiability of bounded-depth circuits).

  A restriction over the variables 0..n-1 is a list v of length n of values in Option Bool; as a
  function it is get v (none beyond n). The code of a bad restriction is the vector of length n of
  rho extended by the sigmas of its block chain. If two restrictions have chains over the same DNF
  with block variables below n, the same side information, and the same code vector, they are equal
  (code_inj): the code agrees with its vector everywhere, so the decoder (Pnp363.dec_rhoL) gives
  back the same restriction.
    * get, vecFrom, get_vec, len_vec, get_out, vec_shift, vec_get, vec_ext, trunc;
    * code_none, code_inj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp364

namespace Found.Pnp365

open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp351 (updL_out)
open Found.Pnp352 (clr)
open Found.Pnp357 (clr_congr)
open Found.Pnp361 (dec dec_congr)
open Found.Pnp362 (Blocks sigs info allB sigs_allB)
open Found.Pnp363 (ChainL dec_rhoL)

/-- Entry i of a list, none beyond its end. -/
def get : List (Option Bool) -> Nat -> Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: l, i + 1 => get l i

/-- The values r s, r (s+1), ..., r (s+k-1). -/
def vecFrom (r : Nat -> Option Bool) : Nat -> Nat -> List (Option Bool)
  | _, 0 => []
  | s, k + 1 => r s :: vecFrom r (s + 1) k

theorem get_vec (r : Nat -> Option Bool) : forall (k s i : Nat), i < k -> get (vecFrom r s k) i = r (s + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | k + 1, s, i + 1, h => by
    show get (vecFrom r (s + 1) k) i = r (s + (i + 1))
    rw [get_vec r k (s + 1) i (Nat.lt_of_succ_lt_succ h), Nat.succ_add s i]
    rfl

theorem len_vec (r : Nat -> Option Bool) : forall (k s : Nat), (vecFrom r s k).length = k
  | 0, _ => rfl
  | k + 1, s => congrArg Nat.succ (len_vec r k (s + 1))

theorem get_out : forall (l : List (Option Bool)) (w : Nat), l.length <= w -> get l w = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, w + 1, h => get_out l w (Nat.le_of_succ_le_succ h)

theorem vec_shift (g : Nat -> Option Bool) : forall (k s : Nat),
    vecFrom (fun i => g (i + 1)) s k = vecFrom g (s + 1) k
  | 0, _ => rfl
  | k + 1, s => congrArg (List.cons (g (s + 1))) (vec_shift g k (s + 1))

/-- A list is the vector of its own entries. -/
theorem vec_get : forall v : List (Option Bool), vecFrom (get v) 0 v.length = v
  | [] => rfl
  | x :: v => by
    show x :: vecFrom (get (x :: v)) 1 v.length = x :: v
    rw [← vec_shift (get (x :: v)) v.length 0]
    exact congrArg (List.cons x) (vec_get v)

theorem vec_ext (r r' : Nat -> Option Bool) : forall (k s : Nat), (forall i, s <= i -> r i = r' i) ->
    vecFrom r s k = vecFrom r' s k
  | 0, _, _ => rfl
  | k + 1, s, h => by
    show r s :: vecFrom r (s + 1) k = r' s :: vecFrom r' (s + 1) k
    rw [h s (Nat.le_refl s), vec_ext r r' k (s + 1) (fun i hi => h i (Nat.le_of_succ_le hi))]

/-- A function that is none from n on agrees with its vector of length n everywhere. -/
theorem trunc (r : Nat -> Option Bool) (n : Nat) (h : forall w, n <= w -> r w = none) :
    forall w, get (vecFrom r 0 n) w = r w := by
  intro w
  cases Nat.lt_or_ge w n with
  | inl hw => rw [get_vec r n 0 w hw, Nat.zero_add]
  | inr hw => rw [get_out _ w (by rw [len_vec]; exact hw), h w hw]

/-- The code of a restriction over n variables is none from n on. -/
theorem code_none (v : List (Option Bool)) (n : Nat) (hv : v.length = n) (bs : Blocks)
    (hB : forall u, u ∈ allB bs -> u < n) : forall w, n <= w -> updL (get v) (sigs bs) w = none := by
  intro w hw
  rw [updL_out w (sigs bs) (get v) (fun x hx => ?_)]
  · exact get_out v w (by rw [hv]; exact hw)
  · cases e : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : x.1 < n := hB x.1 (sigs_allB bs x hx)
      rw [← Found.Pnp329.beq_eq w x.1 e] at h1
      exact absurd hw (Nat.not_le_of_lt h1)

/-- Restrictions with chains over the same DNF, the same side information and the same code vector
    are equal. -/
theorem code_inj (D : DNF) (n : Nat) (v1 v2 : List (Option Bool)) (h1 : v1.length = n)
    (h2 : v2.length = n) (bs1 bs2 : Blocks) (c1 : ChainL D (get v1) bs1) (c2 : ChainL D (get v2) bs2)
    (hB1 : forall u, u ∈ allB bs1 -> u < n) (hB2 : forall u, u ∈ allB bs2 -> u < n)
    (hi : info bs1 = info bs2)
    (hc : vecFrom (updL (get v1) (sigs bs1)) 0 n = vecFrom (updL (get v2) (sigs bs2)) 0 n) :
    v1 = v2 := by
  have e1 := trunc _ n (code_none v1 n h1 bs1 hB1)
  have e2 := trunc _ n (code_none v2 n h2 bs2 hB2)
  have hcode : forall w, updL (get v1) (sigs bs1) w = updL (get v2) (sigs bs2) w := fun w => by
    rw [← e1 w, ← e2 w, hc]
  have hd := dec_congr (info bs2) D _ _ hcode
  have hpt : forall w, get v1 w = get v2 w := fun w => by
    rw [← dec_rhoL bs1 D (get v1) c1 w, ← dec_rhoL bs2 D (get v2) c2 w, hi]
    rw [hd.2]
    exact clr_congr _ _ hd.1 _ w
  rw [← vec_get v1, ← vec_get v2, h1, h2]
  exact vec_ext _ _ n 0 (fun i _ => hpt i)

end Found.Pnp365

#print axioms Found.Pnp365.get_vec
#print axioms Found.Pnp365.len_vec
#print axioms Found.Pnp365.get_out
#print axioms Found.Pnp365.vec_shift
#print axioms Found.Pnp365.vec_get
#print axioms Found.Pnp365.vec_ext
#print axioms Found.Pnp365.trunc
#print axioms Found.Pnp365.code_none
#print axioms Found.Pnp365.code_inj
