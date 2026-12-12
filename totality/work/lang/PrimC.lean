/-
  lang/PrimC — a good constant for the primitive element (TowerExists step T4). Over a field F of characteristic 0
  (lang/ResEuclid.FieldT; n·1 injective), the condition a + n b = 0 with b ≠ 0 holds for at most one natural n. With
  lang/AvoidPick: for M pairs (a_t, b_t), b_t ≠ 0, some n ≤ M gives a_t + n b_t ≠ 0 for all t < M. In the primitive
  element γ = α + cβ, a_t = α_i − α_k and b_t = β_j − β_l (j ≠ l): the sums α_i + cβ_j are pairwise distinct.
    nK               n·1 in F
    alg_diff, alg_cancel     ring identities
    uniq_c           a + n b = 0 = a + n' b, b ≠ 0 ⇒ n = n'
    good_c           the statement above
  Lean 4 core plus lang/ResEuclid and lang/AvoidPick; proofs by hand (lib_ring), no axioms.
-/
import lang.ResEuclid
import lang.AvoidPick

namespace PrimC

open DetChain LibRing
open ResEuclid (FieldT)

theorem alg_diff {S : Type} (P : CRing S) (a b x y : S) :
    P.mul (P.add x (P.neg y)) b = P.add (P.add a (P.mul x b)) (P.neg (P.add a (P.mul y b))) := by
  lib_ring

theorem alg_cancel {S : Type} (P : CRing S) (x b ib : S) (hi : P.mul ib b = P.one) (h : P.mul x b = P.zero) :
    x = P.zero := by
  calc x = P.mul (P.mul ib b) x := by rw [hi]; lib_ring
    _ = P.mul ib (P.mul x b) := by lib_ring
    _ = P.zero := by rw [h]; lib_ring

section
variable {R : Type} (K : CRing R)

/-- n·1. -/
def nK : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (nK n) K.one

variable (F : FieldT K)

/-- **a coincidence fixes the constant**. -/
theorem uniq_c (char0 : ∀ n n' : Nat, K.add (nK K n) (K.neg (nK K n')) = K.zero → n = n') (a b : R) (hb : F.Z.isZ b = false) (n n' : Nat)
    (h1 : F.Z.isZ (K.add a (K.mul (nK K n) b)) = true) (h2 : F.Z.isZ (K.add a (K.mul (nK K n') b)) = true) : n = n' := by
  apply char0
  apply alg_cancel K _ b (F.inv b) (F.inv_mul b hb)
  rw [alg_diff K a b, F.Z.sound _ h1, F.Z.sound _ h2]
  lib_ring

/-- **a good constant**: some n ≤ M makes all a_t + n b_t (t < M) nonzero. -/
theorem good_c (char0 : ∀ n n' : Nat, K.add (nK K n) (K.neg (nK K n')) = K.zero → n = n') (M : Nat) (a b : Nat → R) (hb : ∀ t, F.Z.isZ (b t) = false) :
    Exists fun n : Nat => n < M + 1 ∧ ∀ t, t < M → F.Z.isZ (K.add (a t) (K.mul (nK K n) (b t))) = false :=
  AvoidPick.avoid M (fun t n => F.Z.isZ (K.add (a t) (K.mul (nK K n) (b t))))
    (fun t n n' h1 h2 => uniq_c K F char0 (a t) (b t) (hb t) n n' h1 h2)

end

end PrimC

#print axioms PrimC.alg_diff
#print axioms PrimC.alg_cancel
#print axioms PrimC.uniq_c
#print axioms PrimC.good_c
