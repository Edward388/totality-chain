/-
  T330 piece 2790. found/Pnp2790 -- W53s attack (b5), step b5-3: a zero-sum input set breaks separation.
  Let S be a nonempty set of inputs below n on which every gate's coefficient sum is 0 mod 6. The all-ones input
  splits as the input "zero on S" plus S (lsum_split), so every period-6 gate has the same value at both inputs
  (gval_same), the gate counts agree exactly (cnt_same), and the input that is zero on S witnesses that the list
  does not separate AND (zs_nsep). Gates that do not touch S have sum 0 there, so the condition only concerns the
  gates that meet S: combined with the zero-sum bound of Pnp2560 on the columns of the t gates that meet a set of
  10 (t + 1) inputs, this is the next step of (b5).
    * lsum_split, gval_same, cnt_same, zs_nsep.
  CIC dependence: none.
-/
import found.Pnp2788
namespace Found.Pnp2790
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)

theorem lsum_split (a : Nat -> Nat) (S : Nat -> Bool) : forall n,
    lsum a (fun _ => true) n = lsum a (fun i => !(S i)) n + lsum a S n
  | 0 => rfl
  | n + 1 => by
    show lsum a (fun _ => true) n + a n = (lsum a (fun i => !(S i)) n + cond (!(S n)) (a n) 0) + (lsum a S n + cond (S n) (a n) 0)
    rw [lsum_split a S n]
    generalize lsum a (fun i => !(S i)) n = A
    generalize lsum a S n = B
    cases S n with
    | true =>
      show A + B + a n = A + 0 + (B + a n)
      lib_nat
    | false =>
      show A + B + a n = A + a n + (B + 0)
      lib_nat

theorem gval_same (n : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (S : Nat -> Bool) (hz : md 6 (lsum g.1 S n) = 0) :
    g.2 (lsum g.1 (fun i => !(S i)) n) = g.2 (lsum g.1 (fun _ => true) n) := by
  rw [lsum_split g.1 S n, Found.Pnp2661.per_md 6 g.2 hp (_ + lsum g.1 S n), Found.Pnp2560.md_off _ _ hz,
    <- Found.Pnp2661.per_md 6 g.2 hp]

theorem cnt_same (n : Nat) (S : Nat -> Bool) : forall gs : List Gate, Per gs ->
    (forall g, List.Mem g gs -> md 6 (lsum g.1 S n) = 0) ->
    cnt n (fun i => !(S i)) gs = cnt n (fun _ => true) gs
  | [], _, _ => rfl
  | g :: gs, hp, hz => by
    show cond (g.2 (lsum g.1 (fun i => !(S i)) n)) 1 0 + cnt n (fun i => !(S i)) gs =
      cond (g.2 (lsum g.1 (fun _ => true) n)) 1 0 + cnt n (fun _ => true) gs
    rw [gval_same n g (hp g (.head _)) S (hz g (.head _)),
      cnt_same n S gs (fun g' h => hp g' (.tail _ h)) (fun g' h => hz g' (.tail _ h))]

/-- **A zero-sum input set breaks separation.** -/
theorem zs_nsep (n : Nat) (S : Nat -> Bool) (i0 : Nat) (hi : i0 < n) (hs : S i0 = true) (gs : List Gate) (hp : Per gs)
    (hz : forall g, List.Mem g gs -> md 6 (lsum g.1 S n) = 0) : Not (Sep n gs) := by
  intro h
  apply h (fun _ => true) (fun i => !(S i)) (Found.Pnp2678.andB_one n)
    (Found.Pnp2683.andB_zero _ n i0 hi (by show (!(S i0)) = false; rw [hs]; rfl))
  rw [cnt_same n S gs hp hz]

end Found.Pnp2790

#print axioms Found.Pnp2790.lsum_split
#print axioms Found.Pnp2790.gval_same
#print axioms Found.Pnp2790.cnt_same
#print axioms Found.Pnp2790.zs_nsep
