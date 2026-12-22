/-
  T330 piece 2503. found/Pnp2503 -- W37 tool (cc), step 12: any function of MOD_6 gates as F_3 characters.
  Walls avoided: W51 (a middle gate is an arbitrary function of its bottom gates, expanded by Shannon's rule, so its
  size is a product over its own fan-in only), W38/B6 (exact over F_3).
  For F : List Bool -> Bool and bottom MOD_6 gates G (Pnp2497, read from x : Nat -> Bool), the F_3 value of
  F (G x) is shF G F with emb F (b :: r) = emb F0 r + emb b (emb F1 r + 2 emb F0 r) (shannon3), a sum of at most
  prd3 G = prod_g (5 + 6 (1 + 2|L_g|)^2) characters (len_shF, sum_shF).
    * gvsF, shF, prd3, VGs, shannon3, sum_shF, len_shF.
  CIC dependence: none.
-/
import found.Pnp2497
import lib.Semi
namespace Found.Pnp2503
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod)
open Found.Pnp2468 (emb VL)
open Found.Pnp2469 (E scale sumF sumF_app sumF_scale sumF_prod len_scale chiE)
open Found.Pnp2497 (BGF gvF gF sum_gF len_gF len_app' z_one)

def gvsF (G : List BGF) (x : Nat -> Bool) : List Bool := G.map (fun g => gvF g x)

def shF : List BGF -> (List Bool -> Bool) -> List (Prod Z3 (Nat -> Bool))
  | [], F => [(emb (F []), E)]
  | g :: G, F => shF G (fun r => F (false :: r)) ++
      prodL (gF g) (shF G (fun r => F (true :: r)) ++ scale a2 (shF G (fun r => F (false :: r))))

def prd3 : List BGF -> Nat
  | [] => 1
  | g :: G => (5 + 6 * ((1 + 2 * g.1.length) * (1 + 2 * g.1.length))) * prd3 G

theorem shannon3 (b a c : Bool) :
    emb (cond b c a) = zadd (emb a) (zmul (emb b) (zadd (emb c) (zmul a2 (emb a)))) := by
  cases b <;> cases a <;> cases c <;> rfl

def VGs (n : Nat) : List BGF -> Prop
  | [] => True
  | g :: G => VL n g.1 /\ VGs n G

theorem sum_shF (n : Nat) (x : Nat -> Bool) : forall (G : List BGF) (F : List Bool -> Bool), VGs n G ->
    sumF n (shF G F) x = emb (F (gvsF G x))
  | [], F, _ => by
    show zadd (zmul (emb (F [])) (Found.Pnp2468.chiF n E x)) a0 = emb (F [])
    rw [chiE, z_one]; cases emb (F []) <;> rfl
  | g :: G, F, hv => by
    show sumF n (shF G (fun r => F (false :: r)) ++
      prodL (gF g) (shF G (fun r => F (true :: r)) ++ scale a2 (shF G (fun r => F (false :: r))))) x =
      emb (F (gvF g x :: gvsF G x))
    rw [sumF_app, sumF_prod, sumF_app, sumF_scale, Found.Pnp2497.sum_gF n x g hv.1, sum_shF n x G _ hv.2,
      sum_shF n x G _ hv.2]
    have e : F (gvF g x :: gvsF G x) = cond (gvF g x) (F (true :: gvsF G x)) (F (false :: gvsF G x)) := by
      cases gvF g x <;> rfl
    rw [e, shannon3]

theorem len_shF : forall (G : List BGF) (F : List Bool -> Bool), (shF G F).length <= prd3 G
  | [], _ => Nat.le_refl 1
  | g :: G, F => by
    show (shF G (fun r => F (false :: r)) ++
      prodL (gF g) (shF G (fun r => F (true :: r)) ++ scale a2 (shF G (fun r => F (false :: r))))).length <= _
    rw [len_app', len_prod, len_app', len_scale, len_gF]
    have h0 := len_shF G (fun r => F (false :: r))
    have h1 := len_shF G (fun r => F (true :: r))
    generalize (shF G (fun r => F (false :: r))).length = a at h0 ⊢
    generalize (shF G (fun r => F (true :: r))).length = b at h1 ⊢
    show _ <= (5 + 6 * ((1 + 2 * g.1.length) * (1 + 2 * g.1.length))) * prd3 G
    generalize (1 + 2 * g.1.length) * (1 + 2 * g.1.length) = q
    have s : b + a <= prd3 G + prd3 G := Nat.add_le_add h1 h0
    have t := Nat.add_le_add h0 (Nat.mul_le_mul_left (2 + 3 * q) s)
    apply Nat.le_trans t
    have e : prd3 G + (2 + 3 * q) * (prd3 G + prd3 G) = (5 + 6 * q) * prd3 G := by
      generalize prd3 G = p; lib_nat
    rw [e]; exact Nat.le_refl _

end Found.Pnp2503

#print axioms Found.Pnp2503.shannon3
#print axioms Found.Pnp2503.sum_shF
#print axioms Found.Pnp2503.len_shF
