/-
  lib/GaussMNZ.lean — T46 shared library (G1717): in Gauss's 4p = L² + 27M² the M is nonzero
  (p = k m + 1 prime with 3 ∣ k m).

    not_square      a prime is not a square of a natural number
    int_not_square  a prime is not x·x for an integer x
    gauss_four_p_nz 4p = L² + 27M², L ≡ 1 (mod 3), M ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussFourP
import lib.NormIrr

namespace LibGaussMNZ
open LibMod LibEulerCrit LibZp

theorem not_square (K : Nat) (hK : 1 ≤ K) (hp : Prime1 K) (a : Nat) (h : K + 1 = a * a) : False := by
  have hd : a ∣ K + 1 := ⟨a, h⟩
  cases hp a hd with
  | inl h1 =>
    rw [h1] at h
    have e : K = 0 := Nat.succ.inj h
    rw [e] at hK; exact Nat.not_succ_le_zero 0 hK
  | inr h2 =>
    rw [h2] at h
    have e : (K + 1) * 1 = (K + 1) * (K + 1) := (Nat.mul_one _).trans h
    have e2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos K) e
    have e3 : 0 = K := Nat.succ.inj e2
    rw [← e3] at hK; exact Nat.not_succ_le_zero 0 hK

theorem int_not_square (K : Nat) (hK : 1 ≤ K) (hp : Prime1 K) (x : Int) (h : Int.ofNat (K + 1) = x * x) : False :=
  not_square K hK hp x.natAbs (by
    have := congrArg Int.natAbs h
    rw [LibNormIrr.natAbs_mul'] at this
    exact this)

/-- **Gauss: 4p = L² + 27M², L ≡ 1 (mod 3), M ≠ 0.** -/
theorem gauss_four_p_nz (m : Nat) (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) :
    ∃ L N : Int, (∃ r : Int, L = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (Int.ofNat 3) r)) ∧ N ≠ 0 ∧
      LibInt.intR.mul (Int.ofNat 4) (Int.ofNat (k m + 1))
        = LibInt.intR.add (LibInt.intR.mul L L) (LibInt.intR.mul (Int.ofNat 27) (LibInt.intR.mul N N)) := by
  obtain ⟨r, s, h⟩ := LibGaussFourP.cubic_rep m hp M hM
  refine ⟨LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (Int.ofNat 3)
      (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (Int.ofNat 2) r) (LibInt.intR.neg s)) (LibInt.intR.neg LibInt.intR.one))),
    s, ⟨_, rfl⟩, fun hs => ?_, ?_⟩
  · rw [hs] at h
    refine int_not_square (k m) (Nat.succ_pos _) hp (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) r)) ?_
    rw [h]; show _ = LibInt.intR.mul _ _
    generalize LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) r) = x
    show LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul x x) (LibInt.intR.neg (LibInt.intR.mul x (LibInt.intR.mul (Int.ofNat 3) LibInt.intR.zero))))
      (LibInt.intR.mul (LibInt.intR.mul (Int.ofNat 3) LibInt.intR.zero) (LibInt.intR.mul (Int.ofNat 3) LibInt.intR.zero)) = _
    generalize Int.ofNat 3 = T; lib_ring
  · rw [h]
    show LibInt.intR.mul (LibInt.intR.add (LibInt.intR.one) (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))) _
      = LibInt.intR.add _ (LibInt.intR.mul (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
        (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
          (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)))) _)
    show LibInt.intR.mul _ (LibInt.intR.add (LibInt.intR.add
        (LibInt.intR.mul (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) r))
          (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) r)))
        (LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) r))
          (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) s))))
        (LibInt.intR.mul (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) s)
          (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) s)))
      = LibInt.intR.add (LibInt.intR.mul
        (LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
          (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one LibInt.intR.one) r) (LibInt.intR.neg s)) (LibInt.intR.neg LibInt.intR.one))))
        (LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
          (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one LibInt.intR.one) r) (LibInt.intR.neg s)) (LibInt.intR.neg LibInt.intR.one))))) _
    lib_ring

end LibGaussMNZ

#print axioms LibGaussMNZ.not_square
#print axioms LibGaussMNZ.int_not_square
#print axioms LibGaussMNZ.gauss_four_p_nz
