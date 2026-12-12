/-
  lang/Euc163 — T48/T50: ℤ[θ], θ = (1 + √−163)/2, N(a + bθ) = a² + ab + 41b², 4N = (2a + b)² + 163b²: norm facts and Euclid's lemma.
  (The Dedekind–Hasse step is in DH163.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Ring163
import lang.GaussEuclid
import lang.W36Mul

namespace Euc163

open FTAChain DetChain LibInt


def en (z : Int × Int) : Int := z.1 * z.1 + z.1 * z.2 + 41 * (z.2 * z.2)
def nrm (z : Int × Int) : Nat := Int.natAbs (en z)
def cj (z : Int × Int) : Int × Int := (z.1 + z.2, -z.2)
def Dvd' (a b : Int × Int) : Prop := ∃ c, b = (Ring163.ring163 LibInt.intR).mul a c

theorem sgn (x : Int) : x = Int.ofNat (Int.natAbs x) ∨ x = -Int.ofNat (Int.natAbs x) := by
  cases x with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

theorem le_dest (a b : Nat) (h : a ≤ b) : ∃ c, c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

theorem ab_le (A B : Nat) : A * B ≤ A * A + 41 * (B * B) := by
  cases Nat.le_total A B with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right B h) (Nat.le_trans (Nat.le_add_left _ (A * A)) (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 40))) _))
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left A h) (Nat.le_add_right _ _)

theorem en_rep (z : Int × Int) : ∃ c : Nat, en z = Int.ofNat c := by
  generalize hA : Int.natAbs z.1 = A
  generalize hB : Int.natAbs z.2 = B
  obtain ⟨c, hc⟩ := le_dest _ _ (ab_le A B)
  have e : Int.ofNat c + Int.ofNat A * Int.ofNat B = Int.ofNat A * Int.ofNat A + 41 * (Int.ofNat B * Int.ofNat B) := congrArg Int.ofNat hc
  have opp : en z = Int.ofNat A * Int.ofNat A + 41 * (Int.ofNat B * Int.ofNat B) + -(Int.ofNat A * Int.ofNat B) → ∃ c : Nat, en z = Int.ofNat c :=
    fun h => ⟨c, by rw [h, ← e]; lib_int⟩
  have same : en z = Int.ofNat A * Int.ofNat A + 41 * (Int.ofNat B * Int.ofNat B) + Int.ofNat A * Int.ofNat B → ∃ c : Nat, en z = Int.ofNat c :=
    fun h => ⟨A * A + 41 * (B * B) + A * B, h⟩
  unfold en
  rcases sgn z.1 with h1 | h1 <;> rcases sgn z.2 with h2 | h2 <;> rw [hA] at h1 <;> rw [hB] at h2
  · exact same (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact same (by unfold en; rw [h1, h2]; lib_int)

theorem nrm_cast (z : Int × Int) : Int.ofNat (nrm z) = en z := by
  obtain ⟨c, hc⟩ := en_rep z
  unfold nrm; rw [hc]; rfl

theorem four_nrm (z : Int × Int) : 4 * nrm z = Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) + 163 * (Int.natAbs z.2 * Int.natAbs z.2) := by
  apply Int.ofNat.inj
  show 4 * Int.ofNat (nrm z) = Int.ofNat (Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2)) + 163 * Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2)
  rw [nrm_cast, GaussEuclid.nas, GaussEuclid.nas]; unfold en; lib_int

theorem mul_cj (z : Int × Int) : (Ring163.ring163 LibInt.intR).mul z (cj z) = (en z, 0) := by
  apply Prod.ext
  · show z.1 * (z.1 + z.2) + -(z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2) = z.1 * z.1 + z.1 * z.2 + 41 * (z.2 * z.2)
    lib_int
  · show z.1 * -z.2 + z.2 * (z.1 + z.2) + z.2 * -z.2 = 0
    lib_int

theorem en_mul (x y : Int × Int) : en ((Ring163.ring163 LibInt.intR).mul x y) = en x * en y := by
  show (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) * (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) + (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
      + 41 * ((x.1 * y.2 + x.2 * y.1 + x.2 * y.2) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)) =
    (x.1 * x.1 + x.1 * x.2 + 41 * (x.2 * x.2)) * (y.1 * y.1 + y.1 * y.2 + 41 * (y.2 * y.2))
  lib_int

theorem en_cj (z : Int × Int) : en (cj z) = en z := by
  show (z.1 + z.2) * (z.1 + z.2) + (z.1 + z.2) * -z.2 + 41 * (-z.2 * -z.2) = z.1 * z.1 + z.1 * z.2 + 41 * (z.2 * z.2)
  lib_int

theorem nrm_zero (z : Int × Int) (h : nrm z = 0) : z = (Ring163.ring163 LibInt.intR).zero := by
  have h4 := four_nrm z
  rw [h] at h4
  have hB : Int.natAbs z.2 * Int.natAbs z.2 = 0 := by
    have : 163 * (Int.natAbs z.2 * Int.natAbs z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h4.symm)) (Nat.zero_le _)
    cases nat_mul_zero _ _ this with
    | inl e => exact Nat.noConfusion e
    | inr e => exact e
  have hT : Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h4.symm)) (Nat.zero_le _)
  have b0 : z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  have t0 : 2 * z.1 + z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hT with | inl e => exact e | inr e => exact e)
  have a0 : z.1 = 0 := W36Mul.two_cancel_int z.1 0 (by rw [show 2 * z.1 = 2 * z.1 + z.2 by rw [b0]; lib_int, t0]; rfl)
  exact Prod.ext a0 b0

theorem egcd_base (α β : Int × Int) (hb : β = (Ring163.ring163 LibInt.intR).zero) :
    ∃ d x y, d = (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul x α) ((Ring163.ring163 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Ring163.ring163 LibInt.intR).one, (Ring163.ring163 LibInt.intR).zero, by rw [hb]; lib_ring, ⟨(Ring163.ring163 LibInt.intR).one, by lib_ring⟩, ⟨(Ring163.ring163 LibInt.intR).zero, by rw [hb]; lib_ring⟩⟩

/-- **Euclid's lemma in ℤ[ω].** -/
theorem eeuclid (α β γ x y : Int × Int) (h1 : (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul x α) ((Ring163.ring163 LibInt.intR).mul y β) = (Ring163.ring163 LibInt.intR).one) (h : Dvd' α ((Ring163.ring163 LibInt.intR).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul x γ) ((Ring163.ring163 LibInt.intR).mul y c), by
      calc γ = (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul x α) ((Ring163.ring163 LibInt.intR).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul x α) γ) ((Ring163.ring163 LibInt.intR).mul y ((Ring163.ring163 LibInt.intR).mul β γ)) := by lib_ring
        _ = (Ring163.ring163 LibInt.intR).mul α ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul x γ) ((Ring163.ring163 LibInt.intR).mul y c)) := by rw [hc]; lib_ring⟩

theorem nrm_lt (z : Int × Int) (N : Nat) (h : Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) + 163 * (Int.natAbs z.2 * Int.natAbs z.2) < 4 * (N * N)) :
    nrm z < N * N := by
  cases Nat.lt_or_ge (nrm z) (N * N) with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    rw [← four_nrm] at h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 4 h'))

theorem sq_le (T N : Nat) (h : T ≤ N) : T * T ≤ N * N := Nat.mul_le_mul h h


end Euc163

#print axioms Euc163.sgn
#print axioms Euc163.le_dest
#print axioms Euc163.ab_le
#print axioms Euc163.en_rep
#print axioms Euc163.nrm_cast
#print axioms Euc163.four_nrm
#print axioms Euc163.mul_cj
#print axioms Euc163.en_mul
#print axioms Euc163.en_cj
#print axioms Euc163.nrm_zero
#print axioms Euc163.egcd_base
#print axioms Euc163.nrm_lt
#print axioms Euc163.sq_le
#print axioms Euc163.eeuclid
