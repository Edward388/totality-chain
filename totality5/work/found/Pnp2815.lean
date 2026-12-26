/-
  T330 piece 2815. found/Pnp2815 -- W53s attack (q), step q-1: freezing a gate only needs its own period.
  If a gate function has period k (k = 2 or 3 for gates that only read the sum mod 2 or mod 3) and the coefficient sum
  of the gate on S is 0 mod k, the gate has the same value on 1^n and on the input that is zero on S (gval_same_k).
  So a list in which every gate has some period k_g with its S-sum 0 mod k_g keeps its count (cnt_same_mix) and
  cannot separate AND (zs_nsep_mix). A gate of period 2 costs one condition over Z_2 and a gate of period 3 one over
  Z_3, instead of one over Z_6: freezing only the gates' own residues is the next step of attack (q).
    * gval_same_k, cnt_same_mix, zs_nsep_mix.
  CIC dependence: none.
-/
import found.Pnp2814
namespace Found.Pnp2815
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Sep)

theorem gval_same_k (n k : Nat) (g : Gate) (hp : forall v, g.2 (v + k) = g.2 v) (S : Nat -> Bool) (hz : md k (lsum g.1 S n) = 0) :
    g.2 (lsum g.1 (fun i => !(S i)) n) = g.2 (lsum g.1 (fun _ => true) n) := by
  rw [Found.Pnp2790.lsum_split g.1 S n]
  have e : lsum g.1 S n = md k (lsum g.1 S n) + k * dv k (lsum g.1 S n) := by rw [Nat.add_comm]; exact LibMod.spec k _
  rw [hz, Nat.zero_add] at e
  rw [e]
  exact (Found.Pnp2661.per_mulk k g.2 hp _ _).symm

theorem cnt_same_mix (n : Nat) (S : Nat -> Bool) : forall gs : List Gate,
    (forall g, List.Mem g gs -> Exists fun k => (forall v, g.2 (v + k) = g.2 v) /\ md k (lsum g.1 S n) = 0) ->
    cnt n (fun i => !(S i)) gs = cnt n (fun _ => true) gs
  | [], _ => rfl
  | g :: gs, hz => by
    obtain ⟨k, hk, h0⟩ := hz g (.head _)
    show cond (g.2 (lsum g.1 (fun i => !(S i)) n)) 1 0 + cnt n (fun i => !(S i)) gs =
      cond (g.2 (lsum g.1 (fun _ => true) n)) 1 0 + cnt n (fun _ => true) gs
    rw [gval_same_k n k g hk S h0, cnt_same_mix n S gs (fun g' h => hz g' (.tail _ h))]

/-- **Freezing each gate modulo its own period breaks separation.** -/
theorem zs_nsep_mix (n : Nat) (S : Nat -> Bool) (i0 : Nat) (hi : i0 < n) (hs : S i0 = true) (gs : List Gate)
    (hz : forall g, List.Mem g gs -> Exists fun k => (forall v, g.2 (v + k) = g.2 v) /\ md k (lsum g.1 S n) = 0) :
    Not (Sep n gs) := by
  intro h
  apply h (fun _ => true) (fun i => !(S i)) (Found.Pnp2678.andB_one n)
    (Found.Pnp2683.andB_zero _ n i0 hi (by show (!(S i0)) = false; rw [hs]; rfl))
  rw [cnt_same_mix n S gs hz]

end Found.Pnp2815

#print axioms Found.Pnp2815.gval_same_k
#print axioms Found.Pnp2815.cnt_same_mix
#print axioms Found.Pnp2815.zs_nsep_mix
