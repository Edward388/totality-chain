/-
  ns/K2Box.lean — T37 goal G795cnB2 (fixed truncation): every frequency k of box R has |k|^2 <= 3 R^2, as
  rationals: 3 R^2 - k2 k >= 0. With ns/EnstEnergy.enst_le this bounds the enstrophy of a state by 3 R^2 times its
  energy (not uniformly in R).
    filter_true   members of a filter satisfy the predicate
    sq_abs        x * x = |x|^2 as integers
    sum_le        |x|^2 + |y|^2 + |z|^2 <= 3 R^2 for |x|, |y|, |z| <= R
    k2_box        the statement
    enst_box      enstrophy <= 3 R^2 * energy on box R
  Lean 4 core plus ns/BoxDelta, ns/Triad, ns/EnstEnergy, hodge/NegKernel. Proofs by hand.
-/
import ns.BoxDelta
import ns.Triad
import ns.EnstEnergy
import hodge.NegKernel

namespace K2Box
open LibRat LibRing GalerkinQ FlatV

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem filter_true {α : Type} (p : α → Bool) {x : α} : ∀ l : List α, x ∈ l.filter p → p x = true
  | [], h => nomatch h
  | a :: l, h => by
    unfold List.filter at h
    cases hp : p a with
    | true =>
      rw [hp] at h
      cases h with
      | head _ => exact hp
      | tail _ h' => exact filter_true p l h'
    | false =>
      rw [hp] at h
      exact filter_true p l h

theorem sq_abs : ∀ x : Int, x * x = Int.ofNat (x.natAbs * x.natAbs)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem sum_le (R a b c : Nat) (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R) :
    a * a + b * b + c * c ≤ R * R + R * R + R * R :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul hb hb)) (Nat.mul_le_mul hc hc)

/-- **|k|^2 <= 3 R^2 on box R.** -/
theorem k2_box (R : Nat) (k : K3) (hk : k ∈ box R) :
    ratPos.nn (A (qI (Int.ofNat (R * R + R * R + R * R))) (N (k2 k))) := by
  obtain ⟨h1, h2, h3⟩ := BoxDelta.box_abs R k (filter_true _ _ hk)
  obtain ⟨n, hn⟩ := NegKernel.le_ex (sum_le R _ _ _ h1 h2 h3)
  have es : k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2
      = Int.ofNat (k.1.natAbs * k.1.natAbs + k.2.1.natAbs * k.2.1.natAbs + k.2.2.natAbs * k.2.2.natAbs) := by
    rw [sq_abs k.1, sq_abs k.2.1, sq_abs k.2.2]
    rfl
  have ek : k2 k = qI (Int.ofNat (k.1.natAbs * k.1.natAbs + k.2.1.natAbs * k.2.1.natAbs + k.2.2.natAbs * k.2.2.natAbs)) := by
    show qI (k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2) = _
    rw [es]
  rw [ek, hn]
  have e2 : qI (Int.ofNat (k.1.natAbs * k.1.natAbs + k.2.1.natAbs * k.2.1.natAbs + k.2.2.natAbs * k.2.2.natAbs + n))
      = A (qI (Int.ofNat (k.1.natAbs * k.1.natAbs + k.2.1.natAbs * k.2.1.natAbs + k.2.2.natAbs * k.2.2.natAbs)))
        (qI (Int.ofNat n)) :=
    Triad.qI_add (Int.ofNat (k.1.natAbs * k.1.natAbs + k.2.1.natAbs * k.2.1.natAbs + k.2.2.natAbs * k.2.2.natAbs)) (Int.ofNat n)
  rw [e2]
  have hy : ratPos.nn (qI (Int.ofNat n)) := nn_normQ _ ⟨n, rfl⟩
  revert hy
  generalize qI (Int.ofNat n) = y
  generalize qI (Int.ofNat (k.1.natAbs * k.1.natAbs + k.2.1.natAbs * k.2.1.natAbs + k.2.2.natAbs * k.2.2.natAbs)) = x
  intro hy
  exact PpLip.nn_eq (by lib_ring) hy

/-- **Enstrophy at most 3 R^2 times the energy on box R.** -/
theorem enst_box (R : Nat) (a : K3 → V) :
    ratPos.nn (A (M (qI (Int.ofNat (R * R + R * R + R * R))) (lsumK (fun k => vnorm2 (a k)) (box R)))
      (N (enstrophy R a))) :=
  EnstEnergy.enst_le R _ a (fun k hk => k2_box R k hk)

end K2Box

#print axioms K2Box.filter_true
#print axioms K2Box.sq_abs
#print axioms K2Box.sum_le
#print axioms K2Box.k2_box
#print axioms K2Box.enst_box
