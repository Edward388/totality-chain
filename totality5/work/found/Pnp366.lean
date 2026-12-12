/-
  T330 piece 366. found/Pnp366 -- the code has fewer stars by the number of block variables
  (route W, algorithmic side: twenty-ninth piece toward satisfiability of bounded-depth circuits).

  stars v counts the free entries (none) of a restriction vector. Writing a value on a free variable
  below n removes exactly one star (stars_upd); writing a list of answers on distinct free variables
  below n removes as many stars as the list is long (stars_updL). The variables written by the code
  sigs bs are exactly allB bs (fsts_sigs), so the code of a restriction with l stars has
  l - |allB bs| stars (code_stars).
    * stars, beq_false_of_lt, stars_upd;
    * DistV, stars_updL;
    * fsts_app, fsts_sig, fsts_sigs, code_stars.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp365

namespace Found.Pnp366

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp344 (updL)
open Found.Pnp353 (pick)
open Found.Pnp358 (sig sgn)
open Found.Pnp362 (Blocks sigs allB mem_app_inv)
open Found.Pnp364 (fsts fsts_len mem_fsts)
open Found.Pnp365 (get vecFrom vec_ext vec_get)
open Found.Pnp115 (mem_cons_cases)

/-- The number of free entries. -/
def stars : List (Option Bool) -> Nat
  | [] => 0
  | none :: l => stars l + 1
  | some _ :: l => stars l

theorem beq_false_of_lt (i u : Nat) (h : u < i) : Nat.beq i u = false := by
  cases e : Nat.beq i u with
  | false => rfl
  | true => rw [beq_eq i u e] at h; exact absurd h (Nat.lt_irrefl u)

theorem beq_false_of_gt (i u : Nat) (h : i < u) : Nat.beq i u = false := by
  cases e : Nat.beq i u with
  | false => rfl
  | true => rw [beq_eq i u e] at h; exact absurd h (Nat.lt_irrefl u)

/-- Writing a value on a free variable inside the window removes one star. -/
theorem stars_upd (r : Nat -> Option Bool) (u : Nat) (b : Bool) (hu : r u = none) :
    forall (k s : Nat), s <= u -> u < s + k ->
      stars (vecFrom (upd r u b) s k) + 1 = stars (vecFrom r s k)
  | 0, s, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 (Nat.le_refl s)) (Nat.not_lt_of_le h1)
  | k + 1, s, h1, h2 => by
    show stars (upd r u b s :: vecFrom (upd r u b) (s + 1) k) + 1 = stars (r s :: vecFrom r (s + 1) k)
    cases Nat.lt_or_ge s u with
    | inl hs =>
      rw [upd_other r u s b (beq_false_of_gt s u hs)]
      have ih := stars_upd r u b hu k (s + 1) hs (by rw [Nat.succ_add]; exact h2)
      cases r s with
      | none => show stars (vecFrom (upd r u b) (s + 1) k) + 1 + 1 = stars (vecFrom r (s + 1) k) + 1
                rw [ih]
      | some c => exact ih
    | inr hs =>
      have esu : s = u := Nat.le_antisymm h1 hs
      have htail : vecFrom (upd r u b) (s + 1) k = vecFrom r (s + 1) k :=
        vec_ext _ _ k (s + 1) (fun i hi => upd_other r u i b
          (beq_false_of_lt i u (by rw [← esu]; exact hi)))
      rw [htail, esu, upd_same r u b, hu]
      rfl

/-- Pairwise distinct variables. -/
def DistV : List Nat -> Prop
  | [] => True
  | v :: l => (forall u, u ∈ l -> Nat.beq u v = false) /\ DistV l

/-- Writing answers on distinct free variables below n removes as many stars. -/
theorem stars_updL (n : Nat) : forall (q : List (Nat × Bool)) (r : Nat -> Option Bool),
    DistV (fsts q) -> (forall x, x ∈ q -> r x.1 = none) -> (forall x, x ∈ q -> x.1 < n) ->
    stars (vecFrom (updL r q) 0 n) + q.length = stars (vecFrom r 0 n)
  | [], _, _, _, _ => rfl
  | (v, b) :: q, r, hd, hf, hn => by
    have hd' : (forall u, u ∈ fsts q -> Nat.beq u v = false) /\ DistV (fsts q) := hd
    have hf' : forall x, x ∈ q -> upd r v b x.1 = none := fun x hx => by
      rw [upd_other r v x.1 b (hd'.1 x.1 (mem_fsts q x hx))]
      exact hf x (List.Mem.tail _ hx)
    have ih := stars_updL n q (upd r v b) hd'.2 hf' (fun x hx => hn x (List.Mem.tail _ hx))
    have h1 := stars_upd r v b (hf (v, b) (List.Mem.head q)) n 0 (Nat.zero_le v)
      (by rw [Nat.zero_add]; exact hn (v, b) (List.Mem.head q))
    show stars (vecFrom (updL (upd r v b) q) 0 n) + (q.length + 1) = stars (vecFrom r 0 n)
    rw [← h1, ← ih]
    rfl

theorem fsts_app : forall (p1 p2 : List (Nat × Bool)), fsts (p1 ++ p2) = fsts p1 ++ fsts p2
  | [], _ => rfl
  | x :: p1, p2 => congrArg (List.cons x.1) (fsts_app p1 p2)

theorem fsts_sig (t : Found.Pnp337.Term) : forall B : List Nat, fsts (sig t B) = B
  | [] => rfl
  | v :: B => congrArg (List.cons v) (fsts_sig t B)

theorem fsts_sigs : forall bs : Blocks, fsts (sigs bs) = allB bs
  | [] => rfl
  | (t, S, _) :: bs => by
    show fsts (sig t (pick t S) ++ sigs bs) = pick t S ++ allB bs
    rw [fsts_app, fsts_sig, fsts_sigs bs]

/-- The code of a restriction vector has |allB bs| fewer stars. -/
theorem code_stars (v : List (Option Bool)) (n : Nat) (hv : v.length = n) (bs : Blocks)
    (hd : DistV (allB bs)) (hf : forall u, u ∈ allB bs -> get v u = none)
    (hn : forall u, u ∈ allB bs -> u < n) :
    stars (vecFrom (updL (get v) (sigs bs)) 0 n) + (allB bs).length = stars v := by
  have e := fsts_sigs bs
  have hl : (sigs bs).length = (allB bs).length := by rw [← fsts_len (sigs bs), e]
  have hm : forall x, x ∈ sigs bs -> x.1 ∈ allB bs := fun x hx => by
    rw [← e]; exact mem_fsts _ x hx
  rw [← hl, stars_updL n (sigs bs) (get v) (by rw [e]; exact hd) (fun x hx => hf x.1 (hm x hx))
    (fun x hx => hn x.1 (hm x hx)), ← hv, vec_get v]

end Found.Pnp366

#print axioms Found.Pnp366.beq_false_of_lt
#print axioms Found.Pnp366.beq_false_of_gt
#print axioms Found.Pnp366.stars_upd
#print axioms Found.Pnp366.stars_updL
#print axioms Found.Pnp366.fsts_app
#print axioms Found.Pnp366.fsts_sig
#print axioms Found.Pnp366.fsts_sigs
#print axioms Found.Pnp366.code_stars
