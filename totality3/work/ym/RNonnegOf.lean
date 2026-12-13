/-
  ym/RNonnegOf — T45C-g5 step c9: an eventual lower bound −M δ for every δ > 0 gives RNonneg of ym/YMOpen
  (the sequence is eventually ≥ −e for every e > 0), with δ = e/(M + 1) from the field inverse of ℚ.
    add_one_ne    M ≥ 0 ⇒ M + 1 ≠ 0
    pick_delta    δ = e · invQ (M + 1) (numerator and denominator exchanged): δ > 0, M δ ≤ e
    rnn_of        (∀ δ > 0, ∃ N0, ∀ j, v(N0 + j) ≥ −M δ) ⇒ RNonneg v
  Lean 4 core only, no axioms.
-/
import ym.LatLimU
import ym.YMOpen
import lib.OField
import lib.CReal
import lib.RatField

namespace RNonnegOf

open LibRat LibRing Open.YangMillsC.RatORing

theorem add_one_ne (M : Q) (hM : ratPos.nn M) : ratR.add M ratR.one ≠ ratR.zero := fun h => by
  have h1 : ratPos.nn (ratR.neg ratR.one) := nn_of_eq (show M = ratR.neg ratR.one by
    have e : M = ratR.add (ratR.add M ratR.one) (ratR.neg ratR.one) := by lib_ring
    rw [e, h]; lib_ring) hM
  exact LibRat.one_ne_zero (LibOF.OF.antisymm ratOF ratR.one (LibOF.nn_one ratR ratPos) h1)

/-- **choice of δ from e**: δ = e · invQ (M + 1), where invQ builds the rational by exchanging numerator and
  denominator (lib/RatField), so 0 < δ and M δ ≤ e -/
theorem pick_delta (M e : Q) (hM : ratPos.nn M) (he : ratPos.nn e) (hne : e ≠ ratR.zero) :
    ∃ δ, ratPos.nn δ ∧ δ ≠ ratR.zero ∧ ratO.le (ratR.mul M δ) e ∧ e = ratR.mul δ (ratR.add M ratR.one) := by
  have hM1 := add_one_ne M hM
  have hM1n : ratPos.nn (ratR.add M ratR.one) := ratPos.nn_add _ _ hM (LibOF.nn_one ratR ratPos)
  have hi := LibOF.OF.mul_inv ratOF (ratR.add M ratR.one) hM1
  have hin : ratPos.nn (ratOF.inv (ratR.add M ratR.one)) := LibOF.nn_inv ratR ratPos ratOF _ hM1n hM1
  have hd : ratPos.nn (ratR.mul e (ratOF.inv (ratR.add M ratR.one))) := ratPos.nn_mul _ _ he hin
  have key : e = ratR.mul (ratR.mul e (ratOF.inv (ratR.add M ratR.one))) (ratR.add M ratR.one) := by
    have s : ratR.mul (ratR.mul e (ratOF.inv (ratR.add M ratR.one))) (ratR.add M ratR.one) =
        ratR.mul e (ratR.mul (ratR.add M ratR.one) (ratOF.inv (ratR.add M ratR.one))) := by lib_ring
    rw [s, hi]; lib_ring
  have hd0 : ratR.mul e (ratOF.inv (ratR.add M ratR.one)) ≠ ratR.zero := fun h0 => by
    rw [h0] at key; exact hne (key.trans (by lib_ring))
  refine ⟨_, hd, hd0, ?_, key⟩
  generalize ratR.mul e (ratOF.inv (ratR.add M ratR.one)) = d at hd key
  rw [key]
  show ratPos.nn (sub ratR (ratR.mul d (ratR.add M ratR.one)) (ratR.mul M d))
  exact nn_of_eq (by unfold sub; lib_ring) hd

/-- n ≤ m gives m = n + k (structural induction; core Nat.le.dest brings in propext) -/
theorem le_dest {n m : Nat} (h : n ≤ m) : ∃ k, n + k = m := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem rnn_of (v : Nat → Q) (M : Q) (hM : ratPos.nn M)
    (h : ∀ δ, ratPos.nn δ → δ ≠ ratR.zero → ∃ N0, ∀ j, ratO.le (ratR.neg (ratR.mul M δ)) (v (N0 + j))) :
    Open.YangMills.RNonneg v := by
  intro e he
  have he0 : ratPos.nn e := he.1
  have hne : e ≠ ratR.zero := he.2
  have hM1 := add_one_ne M hM
  have hM1n : ratPos.nn (ratR.add M ratR.one) := ratPos.nn_add _ _ hM (LibOF.nn_one ratR ratPos)
  have hi := LibOF.OF.mul_inv ratOF (ratR.add M ratR.one) hM1
  have hin : ratPos.nn (ratOF.inv (ratR.add M ratR.one)) := LibOF.nn_inv ratR ratPos ratOF _ hM1n hM1
  have hd : ratPos.nn (ratR.mul e (ratOF.inv (ratR.add M ratR.one))) := ratPos.nn_mul _ _ he0 hin
  have key : e = ratR.mul (ratR.mul e (ratOF.inv (ratR.add M ratR.one))) (ratR.add M ratR.one) := by
    have s : ratR.mul (ratR.mul e (ratOF.inv (ratR.add M ratR.one))) (ratR.add M ratR.one) =
        ratR.mul e (ratR.mul (ratR.add M ratR.one) (ratOF.inv (ratR.add M ratR.one))) := by lib_ring
    rw [s, hi]; lib_ring
  have hd0 : ratR.mul e (ratOF.inv (ratR.add M ratR.one)) ≠ ratR.zero := fun h0 => by
    rw [h0] at key; exact hne (key.trans (by lib_ring))
  obtain ⟨N0, hN0⟩ := h _ hd hd0
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := le_dest hn
  rw [← hk]
  have A := hN0 k
  generalize ratR.mul e (ratOF.inv (ratR.add M ratR.one)) = d at A hd key
  generalize v (N0 + k) = w at A ⊢
  rw [key]
  show ratPos.nn (sub ratR w (ratR.neg (ratR.mul d (ratR.add M ratR.one))))
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ A hd)

end RNonnegOf

#print axioms RNonnegOf.add_one_ne
#print axioms RNonnegOf.pick_delta
#print axioms RNonnegOf.le_dest
#print axioms RNonnegOf.rnn_of
