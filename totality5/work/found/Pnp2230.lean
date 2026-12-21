/-
  T330 piece 2230. found/Pnp2230 -- root counting for univariate polynomials over distinct points, and
  the difference polynomial (gap reduction, window 5 side: the round tool of sum-check soundness).

  fil p l keeps the elements of l with p true; its length is cntL p l (len_fil), its elements are in l
  with p true (mem_fil), and it keeps distinctness (dist_fil; PwNe gives LibPoly.Dist, pw_dist). With a
  zero test deq, a polynomial p (coefficient list) that is not all zero has fewer roots among distinct
  points than coefficients (roots_cnt, from LibPoly.roots_lt). dP p q is the coefficient list of p - q
  (ev_dP), of length at most n when both are (len_dP); if p and q differ in value somewhere, dP p q is
  not all zero (dP_nz). So two different polynomials with at most d + 1 coefficients agree on at most d
  of the distinct points (agree_le).
    * fil, len_fil, mem_fil, mem_of_in, pw_dist, dist_fil, roots_cnt, negL, dP, ev_negL, ev_dP, len_negL,
      len_dP, ev_allZ, dP_nz, agree_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2229
import lib.Poly

namespace Found.Pnp2230

set_option autoImplicit false

open DetChain
open LibPoly (ev AllZ Dist roots_lt)
open Found.Pnp237 (Mem)
open Found.Pnp2228 (sumN cnt cntL PwNe)

def fil {β : Type} (p : β -> Bool) : List β -> List β
  | [] => []
  | x :: l => cond (p x) (x :: fil p l) (fil p l)

theorem len_fil {β : Type} (p : β -> Bool) : forall l : List β, (fil p l).length = cntL p l
  | [] => rfl
  | x :: l => by
    show (cond (p x) (x :: fil p l) (fil p l)).length = cnt (p x) + cntL p l
    cases p x with
    | true => show (fil p l).length + 1 = 1 + cntL p l; rw [len_fil p l, Nat.add_comm]
    | false => show (fil p l).length = 0 + cntL p l; rw [len_fil p l, Nat.zero_add]

theorem mem_fil {β : Type} (p : β -> Bool) (b : β) : forall l : List β, b ∈ fil p l -> b ∈ l /\ p b = true
  | [], h => nomatch h
  | x :: l, h => by
    cases hx : p x with
    | true =>
      have h' : b ∈ x :: fil p l := by
        have e : fil p (x :: l) = x :: fil p l := by show cond (p x) _ _ = _; rw [hx]; rfl
        rw [<- e]; exact h
      cases h' with
      | head => exact And.intro (List.Mem.head l) hx
      | tail _ t => exact And.intro (List.Mem.tail x (mem_fil p b l t).1) (mem_fil p b l t).2
    | false =>
      have h' : b ∈ fil p l := by
        have e : fil p (x :: l) = fil p l := by show cond (p x) _ _ = _; rw [hx]; rfl
        rw [<- e]; exact h
      exact And.intro (List.Mem.tail x (mem_fil p b l h').1) (mem_fil p b l h').2

theorem mem_of_in {β : Type} (b : β) : forall l : List β, b ∈ l -> Mem b l
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact Or.inl rfl
    | tail _ t => exact Or.inr (mem_of_in b l t)

variable {R : Type} (K : CRing R)

theorem pw_dist : forall l : List R, PwNe l -> Dist l
  | [], _ => True.intro
  | _ :: l, h => And.intro (fun b hb e => h.1 b (mem_of_in b l hb) e.symm) (pw_dist l h.2)

theorem dist_fil (p : R -> Bool) : forall l : List R, Dist l -> Dist (fil p l)
  | [], _ => True.intro
  | x :: l, h => by
    cases hx : p x with
    | true =>
      show Dist (cond (p x) (x :: fil p l) (fil p l))
      rw [hx]
      exact And.intro (fun b hb => h.1 b (mem_fil p b l hb).1) (dist_fil p l h.2)
    | false =>
      show Dist (cond (p x) (x :: fil p l) (fil p l))
      rw [hx]
      exact dist_fil p l h.2

theorem roots_cnt (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (p els : List R) (hp : Not (AllZ K p)) (hd : Dist els) :
    cntL (fun x => deq (ev K p x)) els < p.length := by
  rw [<- len_fil]
  exact roots_lt K hK p _ hp (dist_fil (fun x => deq (ev K p x)) els hd)
    (fun x hx => (hdeq _).1 (mem_fil _ x els hx).2)

def negL : List R -> List R
  | [] => []
  | b :: q => K.neg b :: negL q

def dP : List R -> List R -> List R
  | [], q => negL K q
  | a :: p, [] => a :: p
  | a :: p, b :: q => K.add a (K.neg b) :: dP p q

theorem ev_negL (x : R) : forall q : List R, ev K (negL K q) x = K.neg (ev K q x)
  | [] => (Found.Pnp2225.neg_zero K).symm
  | b :: q => by
    show K.add (K.neg b) (K.mul x (ev K (negL K q) x)) = K.neg (K.add b (K.mul x (ev K q x)))
    rw [ev_negL x q]
    lib_ring

theorem ev_dP (x : R) : forall p q : List R, ev K (dP K p q) x = K.add (ev K p x) (K.neg (ev K q x))
  | [], q => by
    show ev K (negL K q) x = K.add K.zero (K.neg (ev K q x))
    rw [ev_negL K x q, K.zero_add]
  | a :: p, [] => by
    show ev K (a :: p) x = K.add (ev K (a :: p) x) (K.neg K.zero)
    rw [Found.Pnp2225.neg_zero K, add_zero' K]
  | a :: p, b :: q => by
    show K.add (K.add a (K.neg b)) (K.mul x (ev K (dP K p q) x)) =
      K.add (K.add a (K.mul x (ev K p x))) (K.neg (K.add b (K.mul x (ev K q x))))
    rw [ev_dP x p q]
    lib_ring

theorem len_negL : forall q : List R, (negL K q).length = q.length
  | [] => rfl
  | _ :: q => congrArg Nat.succ (len_negL q)

theorem len_dP : forall (p q : List R) (n : Nat), p.length <= n -> q.length <= n -> (dP K p q).length <= n
  | [], q, n, _, hq => by show (negL K q).length <= n; rw [len_negL K q]; exact hq
  | a :: p, [], n, hp, _ => hp
  | _ :: p, _ :: q, 0, hp, _ => absurd hp (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, n + 1, hp, hq =>
    Nat.succ_le_succ (len_dP p q n (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem ev_allZ (x : R) : forall p : List R, AllZ K p -> ev K p x = K.zero
  | [], _ => rfl
  | c :: p, h => by
    show K.add c (K.mul x (ev K p x)) = K.zero
    rw [h.1, ev_allZ x p h.2, mul_zero K, K.zero_add]

theorem dP_nz (p q : List R) (a : R) (h : Not (ev K p a = ev K q a)) : Not (AllZ K (dP K p q)) := fun hz => by
  have e := ev_allZ K a (dP K p q) hz
  rw [ev_dP K a p q] at e
  exact h (Found.Pnp2228.sub_zero_eq K _ _ e)

/-- Two polynomials with at most d + 1 coefficients that differ somewhere agree on at most d distinct points. -/
theorem agree_le (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (d : Nat) (p q els : List R) (hp : p.length <= d + 1) (hq : q.length <= d + 1) (a : R)
    (hne : Not (ev K p a = ev K q a)) (hd : Dist els) :
    cntL (fun x => deq (K.add (ev K p x) (K.neg (ev K q x)))) els <= d := by
  have hc := roots_cnt K hK deq hdeq (dP K p q) els (dP_nz K p q a hne) hd
  have hc' : cntL (fun x => deq (K.add (ev K p x) (K.neg (ev K q x)))) els < (dP K p q).length := by
    have e : cntL (fun x => deq (ev K (dP K p q) x)) els = cntL (fun x => deq (K.add (ev K p x) (K.neg (ev K q x)))) els :=
      Found.Pnp2228.sumN_congr _ _ (fun x => by show cnt (deq (ev K (dP K p q) x)) = cnt (deq (K.add (ev K p x) (K.neg (ev K q x)))); rw [ev_dP K x p q]) els
    rw [<- e]; exact hc
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hc' (len_dP K p q (d + 1) hp hq))

end Found.Pnp2230

#print axioms Found.Pnp2230.fil
#print axioms Found.Pnp2230.len_fil
#print axioms Found.Pnp2230.mem_fil
#print axioms Found.Pnp2230.mem_of_in
#print axioms Found.Pnp2230.pw_dist
#print axioms Found.Pnp2230.dist_fil
#print axioms Found.Pnp2230.roots_cnt
#print axioms Found.Pnp2230.negL
#print axioms Found.Pnp2230.dP
#print axioms Found.Pnp2230.ev_negL
#print axioms Found.Pnp2230.ev_dP
#print axioms Found.Pnp2230.len_negL
#print axioms Found.Pnp2230.len_dP
#print axioms Found.Pnp2230.ev_allZ
#print axioms Found.Pnp2230.dP_nz
#print axioms Found.Pnp2230.agree_le
