/-
  lib/HeckeRep.lean — T46 shared library: Hecke representatives. Every 2 × 2 integer matrix of determinant n ≥ 1
  is γ [[A, B], [0, D]] with γ ∈ SL_2(ℤ) (Gen of lib/SL2Z), A, B, D natural numbers, A D = n and B < D
  (the left cosets SL_2(ℤ) \ Δ_n used for the Hecke operator T_n).
    red_b         b + k D = B with 0 ≤ B < D, for D ≥ 1 (Euclid division, sign by cases)
    neg_ne_pos    −(m : ℤ) ≠ n + 1
    hecke_rep     det M = n ≥ 1 ⇒ ∃ γ ∈ Gen, γ M = [[A, B], [0, D]], A D = n, B < D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2ZHermite
import lib.NatModBridge

namespace LibHeckeRep
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSL2ZInv LibSL2ZHermite

theorem cast_dm (D q r : Nat) : ((D * q + r : Nat) : Int) = Z.add (Z.mul (D : Int) (q : Int)) (r : Int) := by
  rw [Int.natCast_add, Int.natCast_mul]; rfl

/-- **Division with a nonnegative remainder.** -/
theorem red_b (b : Int) (D : Nat) (hD : 0 < D) :
    ∃ k : Int, ∃ B : Nat, B < D ∧ Z.add b (Z.mul k (D : Int)) = (B : Int) := by
  have hdm := LibNatMod.div_add_mod' hD b.natAbs
  have hlt := Nat.mod_lt b.natAbs hD
  cases Int.natAbs_eq b with
  | inl hb =>
    generalize b.natAbs = β at hb hdm hlt
    have hb' : b = (β : Int) := hb
    subst hb'
    refine ⟨Z.neg ((β / D : Nat) : Int), β % D, hlt, ?_⟩
    have c := cast_dm D (β / D) (β % D)
    rw [hdm] at c
    rw [c]; lib_ring
  | inr hb =>
    generalize b.natAbs = β at hb hdm hlt
    have hb' : b = Z.neg (β : Int) := hb
    subst hb'
    have c := cast_dm D (β / D) (β % D)
    rw [hdm] at c
    rw [c]
    generalize β / D = q at c ⊢
    generalize β % D = r at c hlt ⊢
    cases r with
    | zero => exact ⟨(q : Int), 0, hD, by
        show Z.add (Z.neg (Z.add (Z.mul (D : Int) (q : Int)) Z.zero)) (Z.mul (q : Int) (D : Int)) = Z.zero
        lib_ring⟩
    | succ r' =>
      obtain ⟨E, hE⟩ := Nat.le.dest (Nat.le_of_lt hlt)
      have hEl : E < D := by
        rw [← hE]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self E)
          (show E + 1 ≤ r' + 1 + E by rw [Nat.add_comm (r' + 1) E]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r')) E)
      refine ⟨Z.add (q : Int) Z.one, E, hEl, ?_⟩
      have cD : ((r' + 1 + E : Nat) : Int) = Z.add ((r' + 1 : Nat) : Int) (E : Int) := Int.natCast_add _ _
      rw [hE] at cD
      rw [cD]; lib_ring

theorem neg_ne_pos (m n : Nat) (h : Z.neg (m : Int) = ((n + 1 : Nat) : Int)) : False := by
  have e : ((m + (n + 1) : Nat) : Int) = ((0 : Nat) : Int) := by
    rw [Int.natCast_add]
    show Z.add (m : Int) ((n + 1 : Nat) : Int) = Z.zero
    rw [← h]; lib_ring
  exact Nat.noConfusion (Int.ofNat.inj e)

/-- **Hecke representatives**: det M = n ≥ 1 ⇒ M ∈ SL_2(ℤ) [[A, B], [0, D]] with A D = n, 0 ≤ B < D. -/
theorem hecke_rep (M : M2 Int) (n : Nat) (hdet : det2 Z M = ((n + 1 : Nat) : Int)) :
    ∃ γ : M2 Int, Gen γ ∧ ∃ A B D : Nat,
      mmul Z γ M = ⟨(A : Int), (B : Int), Z.zero, (D : Int)⟩ ∧ A * D = n + 1 ∧ B < D :=
  match herm_pos M with
  | ⟨γ, hγ, A, b, d, e, hd⟩ => by
    rw [hdet] at hd
    cases Int.natAbs_eq d with
    | inr hn =>
      generalize d.natAbs = D at hn
      have hn' : d = Z.neg (D : Int) := hn
      subst hn'
      exact (neg_ne_pos (A * D) n (by rw [Int.natCast_mul, ← hd]; show Z.neg (Z.mul (A : Int) (D : Int)) = Z.mul (A : Int) (Z.neg (D : Int)); lib_ring)).elim
    | inl hp =>
      generalize d.natAbs = D at hp
      have hp' : d = (D : Int) := hp
      subst hp'
      have hAD : A * D = n + 1 := Int.ofNat.inj (show ((A * D : Nat) : Int) = ((n + 1 : Nat) : Int) by rw [Int.natCast_mul]; exact hd)
      have hD : 0 < D := by
        cases D with
        | zero => exact Nat.noConfusion ((Nat.mul_zero A).symm.trans hAD)
        | succ D' => exact Nat.succ_le_succ (Nat.zero_le D')
      obtain ⟨k, B, hB, hk⟩ := red_b b D hD
      refine ⟨mmul Z (e12 Z k) γ, Gen.mul (gen_e12 k) hγ, A, B, D, ?_, hAD, hB⟩
      rw [mmul_assoc, e]
      apply m2_ext
      · show Z.add (Z.mul Z.one (A : Int)) (Z.mul k Z.zero) = (A : Int)
        lib_ring
      · show Z.add (Z.mul Z.one b) (Z.mul k (D : Int)) = (B : Int)
        rw [← hk]; lib_ring
      · show Z.add (Z.mul Z.zero (A : Int)) (Z.mul Z.one Z.zero) = Z.zero
        lib_ring
      · show Z.add (Z.mul Z.zero b) (Z.mul Z.one (D : Int)) = (D : Int)
        lib_ring

end LibHeckeRep

#print axioms LibHeckeRep.cast_dm
#print axioms LibHeckeRep.red_b
#print axioms LibHeckeRep.neg_ne_pos
#print axioms LibHeckeRep.hecke_rep
