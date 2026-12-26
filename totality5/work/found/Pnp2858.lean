/-
  T330 piece 2858. found/Pnp2858 -- W53s attack (X3), step X3-3: the gate-mask filter with Sep.
  With the r = t gate masks gm gs (Pnp2854) as the filter of w53_par (Pnp2852): if gs separates AND (Sep) and on the
  filter set (every gate mask holds an even number of zeros) the mod 2 count never separates, then every zero input
  of the filter set is cut mod 3 and 2^m <= 2^t (1 + K + K^2) (w53_gm). Here t = |gs|, so this gives
  t >= m - O(log m): the 2^t factor of the filter is the limit of this step (the superpolynomial case needs a filter
  with o(t) masks, see PNP_67).
    * allZ_of_mem, len_gm, w53_gm.
  CIC dependence: none.
-/
import found.Pnp2856
namespace Found.Pnp2858
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2852 (zpm allZ)
open Found.Pnp2854 (gm)

theorem allZ_of_mem (m : Nat) (x : Nat -> Bool) : forall mus : List (Nat -> Bool),
    (forall mu, List.Mem mu mus -> zpm mu x m = true) -> allZ m x mus = true
  | [], _ => rfl
  | mu :: mus, h => by
    show (zpm mu x m && allZ m x mus) = true
    rw [h mu (.head _), allZ_of_mem m x mus (fun nu hn => h nu (.tail _ hn))]
    rfl

theorem len_gm : forall gs : List Gate, (gm gs).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg (· + 1) (len_gm gs)

/-- **If mod 2 never separates on the gate-mask filter set, then 2^m <= 2^t (1 + K + K^2).** -/
theorem w53_gm (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hs : Found.Pnp2678.Sep m gs)
    (h2 : forall y, allZ m y (gm gs) = true -> LibAccDagAnd.andB y m = false -> Found.Pnp2832.cut2 m gs y = false) :
    2 ^ m ≤ 2 ^ gs.length * (1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))))) := by
  have q := Found.Pnp2852.w53_par m gs hp (gm gs) (fun y hy hA => by
    cases Found.Pnp2832.sep_or m gs hs y hA with
    | inl hc => rw [h2 y (allZ_of_mem m y (gm gs) hy) hA] at hc; exact nomatch hc
    | inr hc => exact hc)
  rw [len_gm] at q
  exact q

end Found.Pnp2858

#print axioms Found.Pnp2858.allZ_of_mem
#print axioms Found.Pnp2858.len_gm
#print axioms Found.Pnp2858.w53_gm
