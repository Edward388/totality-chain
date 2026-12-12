/-
  hodge/QLe.lean — the order of the chain's rationals in two forms: leQ x y (cross multiplication, used by the
  fixed statements) is the same as ratPos.nn (y − x) (the positive cone of the ordered field ratR, used by the ring
  and order tools). Both directions by hand: the numerator of y − x is y.num·x.den − x.num·y.den before
  reduction, and reduction keeps the sign (normQ_cross).
    nonneg_ex, sub_norm, nn_sub_of_le, sign_of_mul, le_of_nn_sub
  Lean 4 core plus lib/RatField, stmt/bsdf/RealQ.
-/
import lib.RatField
import stmt.bsdf.RealQ

namespace QLe
open LibRat LibInt Open.RQ

theorem nonneg_ex : ∀ z : Int, Int.NonNeg z → ∃ k : Nat, z = Int.ofNat k := fun z hz => by
  cases hz with
  | mk k => exact ⟨k, rfl⟩

/-- y − x in normal form. -/
theorem sub_norm (x y : Q) :
    subQ y x = normQ (y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den) (y.den * x.den)
      (mul_pos' y.den_pos x.den_pos) := by
  show addQ y (normQ (-x.num) x.den x.den_pos) = _
  conv => lhs; rw [self_norm y]
  exact add_nn _ _ _ _ _ _

/-- **leQ x y gives y − x ≥ 0.** -/
theorem nn_sub_of_le {x y : Q} (h : leQ x y) : ratPos.nn (subQ y x) := by
  rw [sub_norm]
  obtain ⟨k, hk⟩ := nonneg_ex _ h
  refine nn_normQ _ ⟨k, ?_⟩
  rw [← hk]; lib_int

theorem sign_of_mul : ∀ (D : Int) (a b : Nat), 0 < a → D * Int.ofNat a = Int.ofNat b → ∃ k : Nat, D = Int.ofNat k
  | Int.ofNat k, _, _, _, _ => ⟨k, rfl⟩
  | Int.negSucc k, a + 1, b, _, h => by
    have e : Int.negSucc k * Int.ofNat (a + 1) = Int.negSucc ((k + 1) * a + k) := rfl
    rw [e] at h
    exact Int.noConfusion h
  | Int.negSucc _, 0, _, ha, _ => (Nat.lt_irrefl 0 ha).elim

/-- **y − x ≥ 0 gives leQ x y.** -/
theorem le_of_nn_sub {x y : Q} (h : ratPos.nn (subQ y x)) : leQ x y := by
  rw [sub_norm] at h
  obtain ⟨n, hn⟩ := h
  have c := normQ_cross (y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den) (y.den * x.den)
    (mul_pos' y.den_pos x.den_pos)
  rw [hn] at c
  obtain ⟨k, hk⟩ := sign_of_mul _ _ _ (normQ _ _ (mul_pos' y.den_pos x.den_pos)).den_pos c
  show Int.NonNeg (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den)
  have e : y.num * Int.ofNat x.den - x.num * Int.ofNat y.den = y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den := by
    lib_int
  rw [e, hk]
  exact Int.NonNeg.mk k

end QLe

#print axioms QLe.nonneg_ex
#print axioms QLe.sub_norm
#print axioms QLe.nn_sub_of_le
#print axioms QLe.sign_of_mul
#print axioms QLe.le_of_nn_sub
