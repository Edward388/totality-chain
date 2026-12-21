/-
  T330 piece 2263. found/Pnp2263 -- interpolation keeps the degree in the other variables, and the
  interpolation of zero values is zero.

  When the values at the interpolation nodes are functions G x of further variables xs, each of degree at
  most d per coordinate, the interpolant evaluated at any point t is again of degree at most d per
  coordinate in xs (per_interp; by induction on the nodes with the Newton step ev_interp_cons: the new
  coefficient is a fixed multiple of G a xs minus the previous interpolant). So the remainder rF and the
  quotient qF of Pnp2262, read as functions of the other coordinates, keep the degree (per_rF, per_qF). The
  interpolant of zero values is zero (interp_zero), so rF of a function vanishing on H is zero (rF_vanish).
    * ev_interp_cons, per_interp, interp_zero, rF_vanish, per_rF, per_qF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2262

namespace Found.Pnp2263

set_option autoImplicit false

open DetChain
open LibPoly (ev addP mulC ev_addP ev_mulC Dist)
open Found.Pnp2233 (PerVar)
open Found.Pnp2234 (per_congr per_const per_add per_mul)
open Found.Pnp2236 (per_neg)
open Found.Pnp2237 (prodV prodLin ev_prodLin interp)
open Found.Pnp2238 (fst_pairs)
open Found.Pnp2261 (neg_zero')
open Found.Pnp2262 (rF qF map_pairs_congr)

variable {R : Type} (K : CRing R)

theorem ev_interp_cons (inv : R -> R) (p : R × R) (rest : List (R × R)) (z : R) :
    ev K (interp K inv (p :: rest)) z =
      K.add (ev K (interp K inv rest) z)
        (K.mul (K.mul (K.add p.2 (K.neg (ev K (interp K inv rest) p.1))) (inv (prodV K (rest.map Prod.fst) p.1)))
          (prodV K (rest.map Prod.fst) z)) := by
  show ev K (addP K _ _) z = _
  rw [ev_addP K z, ev_mulC K, ev_prodLin K]

/-- Interpolation of values of degree at most d per coordinate keeps that degree, at every point t. -/
theorem per_interp (inv : R -> R) (d m : Nat) : forall (pts : List R) (G : R -> List R -> R),
    (forall x, PerVar K d m (G x)) -> forall t : R,
      PerVar K d m (fun xs => ev K (interp K inv (pts.map (fun x => (x, G x xs)))) t)
  | [], _, _, _ => per_congr K d m _ _ (fun _ => rfl) (per_const K d K.zero m)
  | a :: rest, G, h, t => by
    have e : forall xs, K.add (ev K (interp K inv (rest.map (fun x => (x, G x xs)))) t)
        (K.mul (K.mul (K.add (G a xs) (K.neg (ev K (interp K inv (rest.map (fun x => (x, G x xs)))) a)))
          (inv (prodV K rest a))) (prodV K rest t)) =
        ev K (interp K inv ((a :: rest).map (fun x => (x, G x xs)))) t := fun xs => by
      show _ = ev K (interp K inv ((a, G a xs) :: rest.map (fun x => (x, G x xs)))) t
      rw [ev_interp_cons, fst_pairs]
    refine per_congr K d m _ _ e ?_
    have i1 := per_add K d m _ _ (h a) (per_neg K d m _ (per_interp inv d m rest G h a))
    have i2 := per_mul K d 0 m _ (fun _ => inv (prodV K rest a)) i1 (per_const K 0 _ m)
    have i3 := per_mul K d 0 m _ (fun _ => prodV K rest t) i2 (per_const K 0 _ m)
    exact per_add K d m _ _ (per_interp inv d m rest G h t) i3

/-- The interpolant of zero values is zero. -/
theorem interp_zero (inv : R -> R) : forall (l : List R) (t : R),
    ev K (interp K inv (l.map (fun x => (x, K.zero)))) t = K.zero
  | [], _ => rfl
  | a :: l, t => by
    show ev K (interp K inv ((a, K.zero) :: l.map (fun x => (x, K.zero)))) t = K.zero
    rw [ev_interp_cons]
    show K.add (ev K (interp K inv (l.map (fun x => (x, K.zero)))) t)
      (K.mul (K.mul (K.add K.zero (K.neg (ev K (interp K inv (l.map (fun x => (x, K.zero)))) a)))
        (inv (prodV K ((l.map (fun x => (x, K.zero))).map Prod.fst) a)))
        (prodV K ((l.map (fun x => (x, K.zero))).map Prod.fst) t)) = K.zero
    rw [interp_zero inv l t, interp_zero inv l a, neg_zero' K, K.zero_add, K.zero_add, zero_mul' K, zero_mul' K]

/-- The interpolation on H of a function vanishing on H is zero. -/
theorem rF_vanish (inv : R -> R) (H : List R) (f : R -> R) (hf : forall x, x ∈ H -> f x = K.zero) (t : R) :
    rF K inv H f t = K.zero := by
  show ev K (interp K inv (H.map (fun x => (x, f x)))) t = K.zero
  rw [map_pairs_congr f (fun _ => K.zero) H hf]
  exact interp_zero K inv H t

theorem per_rF (inv : R -> R) (d m : Nat) (H : List R) (G : R -> List R -> R) (h : forall x, PerVar K d m (G x))
    (x0 : R) : PerVar K d m (fun xs => rF K inv H (fun t => G t xs) x0) :=
  per_interp K inv d m H G h x0

theorem per_qF (inv : R -> R) (d m : Nat) (H S : List R) (G : R -> List R -> R) (h : forall x, PerVar K d m (G x))
    (x0 : R) : PerVar K d m (fun xs => qF K inv H S (fun t => G t xs) x0) := by
  have hv : forall s, PerVar K d m (fun xs => K.mul (K.add (G s xs) (K.neg (rF K inv H (fun t => G t xs) s)))
      (inv (prodV K H s))) := fun s =>
    per_mul K d 0 m _ (fun _ => inv (prodV K H s))
      (per_add K d m _ _ (h s) (per_neg K d m _ (per_rF K inv d m H G h s))) (per_const K 0 _ m)
  exact per_interp K inv d m S _ hv x0

end Found.Pnp2263

#print axioms Found.Pnp2263.ev_interp_cons
#print axioms Found.Pnp2263.per_interp
#print axioms Found.Pnp2263.interp_zero
#print axioms Found.Pnp2263.rF_vanish
#print axioms Found.Pnp2263.per_rF
#print axioms Found.Pnp2263.per_qF
