/-
  T330 piece 2819. found/Pnp2819 -- W53s attack (q), step q-3: each gate is frozen modulo its detected period.
  kOf F is 2 when the six-value test chk2 passes, else 3 when chk3 passes, else 6 (Pnp2817). A period-6 gate
  function has period kOf F (per_kOf). So for a list of period-6 gates it is enough that each gate's linear form
  vanishes on the set S modulo kOf of that gate: then the AND input and the input with S flipped have the same count
  and the list does not separate AND (zs_nsep_cls). The Z_6 condition is only asked of gates that really have full
  period 6; gates of period 2 or 3 only need a Z_2 or Z_3 condition.
    * kOf, per_kOf, zs_nsep_cls.
  CIC dependence: none.
-/
import found.Pnp2818
namespace Found.Pnp2819
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2678 (Sep)

def kOf (F : Nat -> Bool) : Nat := cond (Found.Pnp2817.chk2 F) 2 (cond (Found.Pnp2817.chk3 F) 3 6)

/-- **A period-6 gate function has its detected period.** -/
theorem per_kOf (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v) : forall v, F (v + kOf F) = F v := by
  unfold kOf
  cases h2 : Found.Pnp2817.chk2 F with
  | true => exact Found.Pnp2817.per2_of_chk F hp h2
  | false =>
    cases h3 : Found.Pnp2817.chk3 F with
    | true => exact Found.Pnp2817.per3_of_chk F hp h3
    | false => exact hp

/-- **Freezing each gate modulo its detected period breaks separation.** -/
theorem zs_nsep_cls (n : Nat) (S : Nat -> Bool) (i0 : Nat) (hi : i0 < n) (hs : S i0 = true) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hz : forall g, List.Mem g gs -> md (kOf g.2) (lsum g.1 S n) = 0) : Not (Sep n gs) :=
  Found.Pnp2815.zs_nsep_mix n S i0 hi hs gs (fun g hg => ⟨kOf g.2, per_kOf g.2 (hp g hg), hz g hg⟩)

end Found.Pnp2819

#print axioms Found.Pnp2819.per_kOf
#print axioms Found.Pnp2819.zs_nsep_cls
