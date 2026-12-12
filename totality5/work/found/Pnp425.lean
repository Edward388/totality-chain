/-
  T330 piece 425. found/Pnp425 -- cutting a decision tree after s free queries (route W,
  algorithmic side: the restriction tree of satisfiability for bounded-depth circuits).

  cut g s T rho follows T from the restriction rho, takes the fixed branch at a query of a variable
  fixed by rho, and after s queries of free variables hands over to g sigma, sigma the path
  restriction. If every g sigma agrees with T on the total assignments consistent with sigma, the
  cut tree computes T below rho (cut_eval). With at most B leaves in each g sigma, the cut tree has
  at most 2^s B leaves (lv_cut).
    * cut;
    * cut_node, cut_eval, pow_pos2, lv_cut.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp424

namespace Found.Pnp425

open Found.Pnp327 (upd upd_same)
open Found.Pnp329 (Cons cons_upd)
open Found.Pnp335 (Ext)
open Found.Pnp339 (DT evalDT)
open Found.Pnp422 (eval_t eval_f)
open Found.Pnp423 (ext_trans ext_upd)
open Found.Pnp424 (lv)

/-- Follow T from rho; after s free queries continue with g at the path restriction. -/
def cut (g : (Nat -> Option Bool) -> DT) : Nat -> DT -> (Nat -> Option Bool) -> DT
  | _, .leaf b, _ => .leaf b
  | 0, .node _ _ _, rho => g rho
  | s + 1, .node v l t, rho => match rho v with
    | some true => cut g (s + 1) t rho
    | some false => cut g (s + 1) l rho
    | none => .node v (cut g s l (upd rho v false)) (cut g s t (upd rho v true))

theorem cut_node (g : (Nat -> Option Bool) -> DT) (s v : Nat) (l t : DT) (rho : Nat -> Option Bool) :
    cut g (s + 1) (.node v l t) rho = (match rho v with
      | some true => cut g (s + 1) t rho
      | some false => cut g (s + 1) l rho
      | none => DT.node v (cut g s l (upd rho v false)) (cut g s t (upd rho v true))) := rfl

theorem cut_eval (g : (Nat -> Option Bool) -> DT) (a : Nat -> Bool) (c : Bool) :
    forall (T : DT) (s : Nat) (rho : Nat -> Option Bool), Cons a rho -> evalDT a T = c ->
      (forall sigma, Ext rho sigma -> Cons a sigma -> evalDT a (g sigma) = c) ->
      evalDT a (cut g s T rho) = c
  | .leaf _, _, _, _, hT, _ => hT
  | .node _ _ _, 0, rho, hc, _, H => H rho (fun _ _ h => h) hc
  | .node v l t, s + 1, rho, hc, hT, H => by
    rw [cut_node]
    cases e : rho v with
    | some b =>
      have hab : a v = b := hc v b e
      cases b with
      | true =>
        exact cut_eval g a c t (s + 1) rho hc ((eval_t a v l t hab).symm.trans hT) H
      | false =>
        exact cut_eval g a c l (s + 1) rho hc ((eval_f a v l t hab).symm.trans hT) H
    | none =>
      cases ha : a v with
      | true =>
        rw [eval_t a v _ _ ha]
        exact cut_eval g a c t s (upd rho v true) (cons_upd a rho v true hc ha)
          ((eval_t a v l t ha).symm.trans hT)
          (fun sg hs hcs => H sg (ext_trans _ _ _ (ext_upd rho v true e) hs) hcs)
      | false =>
        rw [eval_f a v _ _ ha]
        exact cut_eval g a c l s (upd rho v false) (cons_upd a rho v false hc ha)
          ((eval_f a v l t ha).symm.trans hT)
          (fun sg hs hcs => H sg (ext_trans _ _ _ (ext_upd rho v false e) hs) hcs)

theorem pow_pos2 : forall s : Nat, 1 <= 2 ^ s
  | 0 => Nat.le_refl 1
  | s + 1 => Nat.le_trans (pow_pos2 s) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (Nat.le_succ 1)))

/-- At most 2^s B leaves. -/
theorem lv_cut (g : (Nat -> Option Bool) -> DT) (B : Nat) (hB1 : 1 <= B) (hB : forall sigma, lv (g sigma) <= B) :
    forall (T : DT) (s : Nat) (rho : Nat -> Option Bool), lv (cut g s T rho) <= 2 ^ s * B
  | .leaf _, s, _ => Nat.mul_le_mul (pow_pos2 s) hB1
  | .node _ _ _, 0, rho => Nat.le_trans (hB rho) (Nat.le_of_eq (Nat.one_mul B).symm)
  | .node v l t, s + 1, rho => by
    rw [cut_node]
    cases e : rho v with
    | some b =>
      cases b with
      | true => exact lv_cut g B hB1 hB t (s + 1) rho
      | false => exact lv_cut g B hB1 hB l (s + 1) rho
    | none =>
      show lv (cut g s l (upd rho v false)) + lv (cut g s t (upd rho v true)) <= 2 ^ s * 2 * B
      rw [Found.Pnp335.dbl (2 ^ s), Found.Owf3.add_mul']
      exact Nat.add_le_add (lv_cut g B hB1 hB l s _) (lv_cut g B hB1 hB t s _)

end Found.Pnp425

#print axioms Found.Pnp425.cut_node
#print axioms Found.Pnp425.cut_eval
#print axioms Found.Pnp425.pow_pos2
#print axioms Found.Pnp425.lv_cut
