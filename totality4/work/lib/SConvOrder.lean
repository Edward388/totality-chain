/-
  lib/SConvOrder.lean — T46 shared library: limits preserve the order (ordered field, SConv in kSp).
    sconv_nn_approx         x_n ≥ 0, x_n → L ⇒ L + e ≥ 0 for every e > 0
    sconv_nn                x_n ≥ 0, x_n → L ⇒ ¬¬ (L ≥ 0)   (constructive form, as SeqCont.closed_limit)
    sconv_le_approx         x_n ≤ y_n, x_n → L, y_n → M ⇒ L ≤ M + e for every e > 0
    sconv_le_lim            x_n ≤ y_n, x_n → L, y_n → M ⇒ ¬¬ (L ≤ M)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvField

namespace LibSConvOrder
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvField

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem sconv_nn_approx {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) (hnn : ∀ n, P.nn (x n)) :
    ∀ e, PosE K P e → P.nn (K.add L e) := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  have c : Close K P e (x N) L := hN N (Nat.le_refl N)
  have t := P.nn_add _ _ c.1 (hnn N)
  have q : K.add (sub K e (sub K (x N) L)) (x N) = K.add L e := by unfold sub; lib_ring
  rw [q] at t
  exact t

include F in
/-- **The limit of nonnegative terms is (not not) nonnegative.** -/
theorem sconv_nn {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) (hnn : ∀ n, P.nn (x n)) :
    ¬ ¬ P.nn L := fun hn => by
  cases F.total L with
  | inl h => exact hn h
  | inr h =>
    have hL0 : L ≠ K.zero := fun h0 => hn (h0 ▸ P.nn_zero)
    have ha : PosE K P (K.neg L) := ⟨h, fun h0 => hL0 (by
      have q : L = K.neg (K.neg L) := by lib_ring
      rw [q, h0]; lib_ring)⟩
    have hh := half_pos K P F ha
    have t := sconv_nn_approx K P hx hnn _ hh
    have a1 := half_add K P F ha
    have q : K.add L (half K P F (K.neg L)) = K.neg (half K P F (K.neg L)) := by
      lib_lc K [a1] [K.one]
    rw [q] at t
    exact hh.2 (F.antisymm _ hh.1 t)

include F in
theorem sconv_le_approx {x y : Nat → R} {L M : R} (hx : SConv K P (kSp K P) x L) (hy : SConv K P (kSp K P) y M)
    (hxy : ∀ n, le K P (x n) (y n)) : ∀ e, PosE K P e → P.nn (K.add (sub K M L) e) :=
  sconv_nn_approx K P (sconv_sub K P F hy hx) hxy

include F in
/-- **Limits preserve ≤** (constructive form). -/
theorem sconv_le_lim {x y : Nat → R} {L M : R} (hx : SConv K P (kSp K P) x L) (hy : SConv K P (kSp K P) y M)
    (hxy : ∀ n, le K P (x n) (y n)) : ¬ ¬ le K P L M :=
  sconv_nn K P F (sconv_sub K P F hy hx) hxy

end LibSConvOrder

#print axioms LibSConvOrder.sconv_nn_approx
#print axioms LibSConvOrder.sconv_nn
#print axioms LibSConvOrder.sconv_le_approx
#print axioms LibSConvOrder.sconv_le_lim
