/-
  T330 piece 2848. found/Pnp2848 -- W53s attack (b1b), step b1b-5a: a sparse F_3 filter turns a partial mod 3 colour
  into an exponential bound.
  Let Q be an F_3 polynomial (a list of terms, Pnp2587.evalL) with value 1 on every input whose first m bits are 1,
  and suppose every input y with a zero where Q(y) is nonzero is cut mod 3 (cut3, Pnp2832). Then AND_m = Q * topP
  on all inputs, with topP the period-3 top over the gates (Pnp2589.topP; top_val gives its value): where Q(y) = 0
  both sides are 0, at the all-ones input both are 1, and elsewhere the cut makes topP(y) = 0. The product has
  |Q| (1 + K + K^2) terms, so no_sparse gives 2^m <= |Q| (1 + K + K^2) (w53_sp3). Pnp2846 is the case
  Q = indicator of an even number of zeros (2 terms); the full mod 3 colour (Pnp2835) is Q = 1. So a period-6 list
  separating AND needs, for the mod 3 side, only a filter with few terms that is nonzero only where mod 3 cuts:
  W53s follows if every Sep list has such a filter with |Q| <= 2^(m/2) for mod 3 or for mod 2 (statement W53flt).
    * top_val, sp3_id, w53_sp3.
  CIC dependence: none.
-/
import found.Pnp2847
namespace Found.Pnp2848
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2587 (F3 add mul bit chi evalL no_sparse)
open Found.Pnp2587.F3
open Found.Pnp2579 (Gate gval)
open Found.Pnp2588 (Poly zm chi_zm ofN ofN_add gPoly ev_gPoly len_gPoly interp3 mulP ev_mulP len_mulP)
open Found.Pnp2589 (cnt topP gatesP ev_gates len_gatesP)

theorem top_val (n c : Nat) (T : Nat -> Bool) (hT : forall v, T (v + 3) = T v) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) (x : Nat -> Bool) :
    evalL n (topP n c T gs) x = bit (T (c + cnt n x gs)) := by
  rw [interp3 T hT, ofN_add]
  unfold topP
  rw [ev_gPoly]
  show Found.Pnp2588.ip3 (T 0) (T 1) (T 2) (add (mul (ofN c) (chi zm x n)) (evalL n (gatesP n gs) x)) = _
  rw [chi_zm, Found.Pnp2587.mul_one, ev_gates n x gs hp]

/-- **AND_m is the filter times the top polynomial.** -/
theorem sp3_id (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (Q : Poly) (hQ1 : forall y, LibAccDagAnd.andB y m = true -> evalL m Q y = o)
    (h3 : forall y, Not (evalL m Q y = z) -> LibAccDagAnd.andB y m = false -> Found.Pnp2832.cut3 m gs y = true)
    (y : Nat -> Bool) :
    bit (LibAccDagAnd.andB y m) = evalL m (mulP Q (topP m 0 (Found.Pnp2835.T3 (cnt m (fun _ => true) gs)) gs)) y := by
  rw [ev_mulP, top_val m 0 _ (Found.Pnp2835.T3_per _) gs hp y, Nat.zero_add]
  cases hA : LibAccDagAnd.andB y m with
  | true =>
    rw [hQ1 y hA, Found.Pnp2835.cnt_one m gs y hA]
    show o = mul o (bit (Found.Pnp2835.T3 _ _))
    unfold Found.Pnp2835.T3
    rw [Found.Pnp2825.beq_self]
    rfl
  | false =>
    cases hq : evalL m Q y with
    | z => rfl
    | o =>
      have c := h3 y (fun e => by rw [hq] at e; exact nomatch e) hA
      unfold Found.Pnp2832.cut3 at c
      unfold Found.Pnp2835.T3
      cases hb : Nat.beq (md 3 (cnt m y gs)) (md 3 (cnt m (fun _ => true) gs)) with
      | false => rfl
      | true => rw [hb] at c; exact nomatch c
    | t =>
      have c := h3 y (fun e => by rw [hq] at e; exact nomatch e) hA
      unfold Found.Pnp2832.cut3 at c
      unfold Found.Pnp2835.T3
      cases hb : Nat.beq (md 3 (cnt m y gs)) (md 3 (cnt m (fun _ => true) gs)) with
      | false => rfl
      | true => rw [hb] at c; exact nomatch c

/-- **A sparse mod 3 filter gives 2^m <= |Q| (1 + K + K^2).** -/
theorem w53_sp3 (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (Q : Poly) (hQ1 : forall y, LibAccDagAnd.andB y m = true -> evalL m Q y = o)
    (h3 : forall y, Not (evalL m Q y = z) -> LibAccDagAnd.andB y m = false -> Found.Pnp2832.cut3 m gs y = true) :
    2 ^ m ≤ Q.length * (1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))))) := by
  have hl : (mulP Q (topP m 0 (Found.Pnp2835.T3 (cnt m (fun _ => true) gs)) gs)).length = Q.length * (1 + ((1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) +
      (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))) * (1 + gs.length * (4 * (1 + (2 * m + 2 * m * (2 * m))))))) := by
    rw [len_mulP]
    unfold topP
    rw [len_gPoly]
    show Q.length * (1 + ((gatesP m gs).length + 1 + ((gatesP m gs).length + 1) * ((gatesP m gs).length + 1))) = _
    rw [len_gatesP, Nat.add_comm _ 1]
  rw [<- hl]
  cases Found.Pnp2581.lt_or_ge' (mulP Q (topP m 0 (Found.Pnp2835.T3 (cnt m (fun _ => true) gs)) gs)).length (2 ^ m) with
  | inr g => exact g
  | inl l =>
    obtain ⟨U, hU⟩ := Found.Pnp2589.exists_out m _ l
    exact False.elim (no_sparse m _ (sp3_id m gs hp Q hQ1 h3) U hU)

end Found.Pnp2848

#print axioms Found.Pnp2848.top_val
#print axioms Found.Pnp2848.sp3_id
#print axioms Found.Pnp2848.w53_sp3
