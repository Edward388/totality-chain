/-
  T330 piece 2544. found/Pnp2544 -- W37 attack (pp), step 5c: any top accepting set (all of W53 for bounded fan-in).
  Walls avoided: W53 (Pnp2524: the Hard top sets) for bottom gates of bounded fan-in; Tardos-Barrington 1998 (original
  checked; their weak representation allows any accepting set). The top gate outputs A (N mod 2, N mod 3) for an
  arbitrary A : Bool -> S3 -> Bool (Pnp2524.topA). On the k blocks of Pnp2538 the mod-3 part of N is a constant q0,
  so on block inputs the formula is A (par N) q0, a function of the parity of N alone: a constant (impossible, since
  AND_k takes both values), the parity, or its negation (impossible by Pnp2530.no_par_and). So with an F_3
  representation of degree D and gates that miss a block, no top set gives AND_n (tb_any); for bottom MOD_6 gates of
  fan-in at most d this holds once 2(d+2) 2^(d+1) < s and (d+1) s <= n (tb_anyG).
    * and_ones, and_zero, tb_any, tb_anyG.
  CIC dependence: none.
-/
import found.Pnp2542
namespace Found.Pnp2544
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (andB shx)
open Found.Pnp2469 (sumF)
open Found.Pnp2492 (S3)
open Found.Pnp2496 (par m3)
open Found.Pnp2497 (fz cz cz_m3 BGF VG3 sumB topL)
open Found.Pnp2530 (sumH AllInd no_par_and)
open Found.Pnp2532 (DegL)
open Found.Pnp2536 (inp)
open Found.Pnp2538 (NE blocks)
open Found.Pnp2540 (and_iff and_inp fz_inj comp sum_comp)
open Found.Pnp2542 (FanL deg_topL sum_topL gts sum_gts all_ind)

theorem and_ones (k : Nat) : andB k (fun _ => true) = true := (and_iff k _).2 (fun _ _ => rfl)

theorem and_zero : forall k : Nat, 1 <= k -> andB k (fun _ => false) = false
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

/-- **Any top accepting set: no depth-2 formula of this kind computes AND_n.** -/
theorem tb_any (n s D k : Nat) (P : List (Prod Z3 (Nat -> Bool))) (hP : DegL n D P) (hs : (D + D) * 2 ^ k < s)
    (hk : 1 <= k) (hn : k * s <= n) (k0 : Nat) (G : List ((Nat -> Bool) -> Bool)) (A : Bool -> S3 -> Bool)
    (hrep : forall x, sumF n P x = cz (k0 + sumH x G))
    (hind : forall ys : List (Nat -> Bool), ys.length = k -> AllInd k (comp s ys G))
    (hf : forall x, A (par (k0 + sumH x G)) (m3 (k0 + sumH x G)) = andB n x) : False := by
  have ⟨ys, hl, hne, hI⟩ := blocks n s D k P hP hs
  have hm : forall eps, m3 (k0 + sumH (inp s ys eps) G) = m3 (k0 + sumH (fun _ => true) G) := by
    intro eps
    have t := hI eps
    rw [hrep, hrep, cz_m3, cz_m3] at t
    exact fz_inj _ _ t
  have hv : forall eps, A (par (k0 + sumH (inp s ys eps) G)) (m3 (k0 + sumH (fun _ => true) G)) = andB k eps := by
    intro eps
    have t := hf (inp s ys eps)
    rw [hm eps, and_inp n s ys hne (by rw [hl]; exact hn) eps, hl] at t
    exact t
  generalize m3 (k0 + sumH (fun _ => true) G) = q at hv
  cases e0 : A false q with
  | false =>
    cases e1 : A true q with
    | false =>
      have t := hv (fun _ => true)
      rw [and_ones] at t
      cases ep : par (k0 + sumH (inp s ys (fun _ => true)) G) with
      | false => rw [ep, e0] at t; exact Bool.noConfusion t
      | true => rw [ep, e1] at t; exact Bool.noConfusion t
    | true =>
      apply no_par_and k hk k0 (comp s ys G) (hind ys hl) false
      intro eps
      rw [sum_comp]
      have t := hv eps
      cases ep : par (k0 + sumH (inp s ys eps) G) with
      | false => rw [ep, e0] at t; rw [← t]; rfl
      | true => rw [ep, e1] at t; rw [← t]; rfl
  | true =>
    cases e1 : A true q with
    | false =>
      apply no_par_and k hk k0 (comp s ys G) (hind ys hl) true
      intro eps
      rw [sum_comp]
      have t := hv eps
      cases ep : par (k0 + sumH (inp s ys eps) G) with
      | false => rw [ep, e0] at t; rw [← t]; rfl
      | true => rw [ep, e1] at t; rw [← t]; rfl
    | true =>
      have t := hv (fun _ => false)
      rw [and_zero k hk] at t
      cases ep : par (k0 + sumH (inp s ys (fun _ => false)) G) with
      | false => rw [ep, e0] at t; exact Bool.noConfusion t
      | true => rw [ep, e1] at t; exact Bool.noConfusion t

/-- **Depth-2 MOD_6 with any top set and bottom fan-in d does not compute AND_n** once
    ((d + 2) + (d + 2)) 2^(d+1) < s and (d + 1) s <= n. -/
theorem tb_anyG (n d s k0 : Nat) (G : List BGF) (A : Bool -> S3 -> Bool) (hf : FanL d G) (hv : VG3 n G)
    (hs : ((d + 2) + (d + 2)) * 2 ^ (d + 1) < s) (hn : (d + 1) * s <= n)
    (h : forall x : Nat -> Bool, A (par (k0 + sumB x G)) (m3 (k0 + sumB x G)) = andB n x) : False :=
  tb_any n s (d + 2) (d + 1) (topL G k0) (deg_topL n d G k0 hf) hs (Nat.succ_le_succ (Nat.zero_le d)) hn k0 (gts G) A
    (fun x => by rw [sum_topL n x G k0 hv, sum_gts])
    (fun ys _ => all_ind s d ys G hf)
    (fun x => by rw [sum_gts]; exact h x)

end Found.Pnp2544

#print axioms Found.Pnp2544.and_ones
#print axioms Found.Pnp2544.and_zero
#print axioms Found.Pnp2544.tb_any
#print axioms Found.Pnp2544.tb_anyG
