/-
  T330 piece 2548. found/Pnp2548 -- W37 attack (pp), step 5e: depth-2 MOD_6 with few large bottom gates.
  Walls avoided: W53 (Pnp2524) when all but t bottom gates read at most d bits after a restriction; combines window 4's
  large-gate removal (lib/acc/AccKillJunta, kj_and / kj_big / kj_small) with Pnp2546. Abstract form: an input map X
  from u in {0,1}^G to x with AND_n'(X u) = NOR_G(u); the large gates are constant on the image of X; every small gate,
  read through X, depends only on a list K of at most d coordinates of u below G. Each small gate then is the junta
  (K, r |-> gate (X (lk K r))) where lk K r reads r back by position (lk_rd), so the count of true gates on X u is a
  constant plus a junta count (sum_split). If a top A (N mod 2, N mod 3) computed AND_n' with
  (d + d) 2^(d+1) < s and (d + 1) s <= G, then Pnp2546.tb_junta_nor would give a contradiction (tb_kill).
    * lk, agree_upd, lk_rd, agree_mem, sumH_app, BigOK, SmallOK, sum_big, small_juntas, a9, tb_kill.
  CIC dependence: none.
-/
import found.Pnp2546
import lib.Semi
namespace Found.Pnp2548
set_option autoImplicit false
open Found.Pnp2468 (andB)
open Found.Pnp2492 (S3)
open Found.Pnp2496 (par m3)
open Found.Pnp2530 (sumH)
open Found.Pnp2542 (beq_eq beq_self)
open Found.Pnp2546 (rdK VK JG jv jts FanJ VJ AgreeK rdK_cong tb_junta_nor)

/-- Read the bit of coordinate g from r, by the first position of g in K. -/
def lk : List Nat -> List Bool -> Nat -> Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | j :: K, b :: r, g => cond (Found.Pnp2530.beqN j g) b (lk K r g)

theorem agree_upd (u f : Nat -> Bool) (j : Nat) : forall K : List Nat, AgreeK f u K ->
    AgreeK (fun g => cond (Found.Pnp2530.beqN j g) (u j) (f g)) u K
  | [], _ => trivial
  | g :: K, h => by
    refine ⟨?_, agree_upd u f j K h.2⟩
    show cond (Found.Pnp2530.beqN j g) (u j) (f g) = u g
    cases e : Found.Pnp2530.beqN j g with
    | true => rw [beq_eq j g e]; rfl
    | false => exact h.1

theorem lk_rd (u : Nat -> Bool) : forall K : List Nat, AgreeK (lk K (rdK u K)) u K
  | [] => trivial
  | j :: K => by
    refine ⟨?_, agree_upd u (lk K (rdK u K)) j K (lk_rd u K)⟩
    show cond (Found.Pnp2530.beqN j j) (u j) (lk K (rdK u K) j) = u j
    rw [beq_self]; rfl

/-- The List.Mem form of agreement. -/
theorem agree_mem (u u' : Nat -> Bool) : forall K : List Nat, AgreeK u u' K -> forall g, List.Mem g K -> u g = u' g
  | [], _, _, hm => nomatch hm
  | _ :: K, h, g, hm => by
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact agree_mem u u' K h.2 g hm'

theorem sumH_app (x : Nat -> Bool) : forall A B : List ((Nat -> Bool) -> Bool), sumH x (A ++ B) = sumH x A + sumH x B
  | [], B => (Nat.zero_add _).symm
  | h :: A, B => by
    show cond (h x) (sumH x (A ++ B) + 1) (sumH x (A ++ B)) = cond (h x) (sumH x A + 1) (sumH x A) + sumH x B
    rw [sumH_app x A B]
    cases h x with
    | true => show sumH x A + sumH x B + 1 = sumH x A + 1 + sumH x B; generalize sumH x A = a; generalize sumH x B = b; lib_nat
    | false => rfl

/-- The large gates are constant on the image of X. -/
def BigOK (X : (Nat -> Bool) -> (Nat -> Bool)) : List ((Nat -> Bool) -> Bool) -> Prop
  | [] => True
  | b :: bs => (forall u u', b (X u) = b (X u')) /\ BigOK X bs

/-- Every small gate, read through X, depends only on at most d coordinates of u below G. -/
def SmallOK (X : (Nat -> Bool) -> (Nat -> Bool)) (G d : Nat) : List ((Nat -> Bool) -> Bool) -> Prop
  | [] => True
  | b :: bs => (Exists fun K : List Nat => K.length <= d /\ VK G K /\
      forall u u', AgreeK u u' K -> b (X u) = b (X u')) /\ SmallOK X G d bs

theorem sum_big (X : (Nat -> Bool) -> (Nat -> Bool)) (u u' : Nat -> Bool) :
    forall bs : List ((Nat -> Bool) -> Bool), BigOK X bs -> sumH (X u) bs = sumH (X u') bs
  | [], _ => rfl
  | b :: bs, h => by
    show cond (b (X u)) (sumH (X u) bs + 1) (sumH (X u) bs) = cond (b (X u')) (sumH (X u') bs + 1) (sumH (X u') bs)
    rw [h.1 u u', sum_big X u u' bs h.2]

theorem small_juntas (X : (Nat -> Bool) -> (Nat -> Bool)) (G d : Nat) :
    forall bs : List ((Nat -> Bool) -> Bool), SmallOK X G d bs ->
    Exists fun J : List JG => FanJ d J /\ VJ G J /\ forall u, sumH u (jts J) = sumH (X u) bs
  | [], _ => ⟨[], trivial, trivial, fun _ => rfl⟩
  | b :: bs, h => by
    have ⟨K, hK, hv, hd⟩ := h.1
    have ⟨J, hf, hvJ, hs⟩ := small_juntas X G d bs h.2
    refine ⟨(K, fun r => b (X (lk K r))) :: J, ⟨hK, hf⟩, ⟨hv, hvJ⟩, fun u => ?_⟩
    show cond (b (X (lk K (rdK u K)))) (sumH u (jts J) + 1) (sumH u (jts J)) =
      cond (b (X u)) (sumH (X u) bs + 1) (sumH (X u) bs)
    rw [hd _ u (lk_rd u K), hs u]

theorem a9 (c a b : Nat) : c + (a + b) = c + a + b := by lib_nat

/-- **Depth-2 MOD_6 with large gates constant under X and small gates depending on at most d coordinates
    does not compute AND_n'** when (d + d) 2^(d+1) < s and (d + 1) s <= G. -/
theorem tb_kill (G d s c n' : Nat) (X : (Nat -> Bool) -> (Nat -> Bool)) (bigs smalls : List ((Nat -> Bool) -> Bool))
    (A : Bool -> S3 -> Bool) (hX : forall u, andB n' (X u) = andB G (fun g => !(u g)))
    (hb : BigOK X bigs) (hsm : SmallOK X G d smalls)
    (hs : (d + d) * 2 ^ (d + 1) < s) (hn : (d + 1) * s <= G)
    (h : forall x : Nat -> Bool, A (par (c + sumH x (bigs ++ smalls))) (m3 (c + sumH x (bigs ++ smalls))) = andB n' x) :
    False := by
  have ⟨J, hf, hv, hJ⟩ := small_juntas X G d smalls hsm
  refine tb_junta_nor G d s (c + sumH (X (fun _ => true)) bigs) J A hf hv hs hn (fun u => ?_)
  have t := h (X u)
  rw [sumH_app, sum_big X u (fun _ => true) bigs hb, ← hJ u, a9, hX u] at t
  exact t

end Found.Pnp2548

#print axioms Found.Pnp2548.agree_upd
#print axioms Found.Pnp2548.lk_rd
#print axioms Found.Pnp2548.agree_mem
#print axioms Found.Pnp2548.sumH_app
#print axioms Found.Pnp2548.sum_big
#print axioms Found.Pnp2548.small_juntas
#print axioms Found.Pnp2548.a9
#print axioms Found.Pnp2548.tb_kill
