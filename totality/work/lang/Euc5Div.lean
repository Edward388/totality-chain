/-
  lang/Euc5Div — T49 (general α at ℓ = 5, step 13): **division with remainder in ℤ[ζ_5]**. If N5(β) = n = M + 1, then
  for every α there is q with N5(α − qβ) < n. With β* = cj β · sg2 β · sg3 β (so β β* = (n, 0, 0, 0)), Euc5Near gives
  q with N5(αβ* − nq) < n⁴; αβ* − nq = (α − qβ)β*, N5 is multiplicative (Euc5Norm) and natural (Euc5Pos), and
  N5(β*)·n = n⁴, so N5(α − qβ)·n⁴ < n⁵.
    scal, nat_mul_cancel, ediv5
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Norm
import lang.Euc5Near
import lang.Euc5Pos

namespace Euc5Div

open Euc5Form Euc5Norm

theorem scal (q0 q1 q2 q3 n : Int) :
    (Cyclo5.cyc5 LibInt.intR).mul (q0, q1, q2, q3) (n, 0, 0, 0) = (n * q0, n * q1, n * q2, n * q3) := by
  show (((q0 * n) + (-(((q1 * 0) + (q2 * 0)) + (q3 * 0)))) + ((q2 * 0) + (q3 * 0)),
      (((q0 * 0) + (q1 * n)) + (-(((q1 * 0) + (q2 * 0)) + (q3 * 0)))) + (q3 * 0),
      (((q0 * 0) + (q1 * 0)) + (q2 * n)) + (-(((q1 * 0) + (q2 * 0)) + (q3 * 0))),
      ((((q0 * 0) + (q1 * 0)) + (q2 * 0)) + (q3 * n)) + (-(((q1 * 0) + (q2 * 0)) + (q3 * 0))))
    = (n * q0, n * q1, n * q2, n * q3)
  exact tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)

theorem nat_mul_cancel (r m K : Nat) (h : r * K < m * K) : r < m :=
  match Nat.lt_or_ge r m with
  | .inl h' => h'
  | .inr h' => absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right K h')) (Nat.lt_irrefl _)

/-- **Euclidean division in ℤ[ζ_5].** -/
theorem ediv5 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) (M : Nat) (hβ : N5 b0 b1 b2 b3 = Int.ofNat (M + 1)) :
    ∃ q : Int × Int × Int × Int, ∃ r : Nat,
      N5 ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).1
        ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).2.1
        ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).2.2.1
        ((Cyclo5.cyc5 LibInt.intR).add (a0, a1, a2, a3) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q (b0, b1, b2, b3)))).2.2.2
        = Int.ofNat r ∧ r < M + 1 := by
  generalize hB : (b0, b1, b2, b3) = β
  generalize (a0, a1, a2, a3) = α
  -- β* and β β* = (n, 0, 0, 0)
  generalize hS : (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (cj β) (sg2 β)) (sg3 β) = βs
  have hbb : (Cyclo5.cyc5 LibInt.intR).mul β βs = (Int.ofNat (M + 1), 0, 0, 0) := by
    rw [← hS, show (Cyclo5.cyc5 LibInt.intR).mul β ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (cj β) (sg2 β)) (sg3 β))
      = Nm β by unfold Nm; lib_ring, ← hB, nm_coord]
    show (N5 b0 b1 b2 b3, (0 : Int), (0 : Int), (0 : Int)) = _
    rw [hβ]
  generalize hX : (Cyclo5.cyc5 LibInt.intR).mul α βs = X
  match Euc5Near.near M X.1 X.2.1 X.2.2.1 X.2.2.2 with
  | ⟨q0, q1, q2, q3, hq⟩ =>
    refine ⟨(q0, q1, q2, q3), ?_⟩
    generalize hR : (Cyclo5.cyc5 LibInt.intR).add α ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul (q0, q1, q2, q3) β)) = ρ
    -- ρ β* = X − n q
    have hRX : (Cyclo5.cyc5 LibInt.intR).mul ρ βs
        = (X.1 - Int.ofNat (M + 1) * q0, X.2.1 - Int.ofNat (M + 1) * q1, X.2.2.1 - Int.ofNat (M + 1) * q2,
          X.2.2.2 - Int.ofNat (M + 1) * q3) := by
      rw [← hR, show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).add α ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul (q0, q1, q2, q3) β))) βs
        = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul α βs) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul (q0, q1, q2, q3) ((Cyclo5.cyc5 LibInt.intR).mul β βs))) by lib_ring,
        hbb, scal, hX]
      all_goals exact rfl
    -- multiplicativity
    have hmul := n5_mul ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 βs.1 βs.2.1 βs.2.2.1 βs.2.2.2
    have hmb := n5_mul b0 b1 b2 b3 βs.1 βs.2.1 βs.2.2.1 βs.2.2.2
    rw [show ((ρ.1, ρ.2.1, ρ.2.2.1, ρ.2.2.2) : Int × Int × Int × Int) = ρ from rfl,
      show ((βs.1, βs.2.1, βs.2.2.1, βs.2.2.2) : Int × Int × Int × Int) = βs from rfl, hRX] at hmul
    rw [show ((βs.1, βs.2.1, βs.2.2.1, βs.2.2.2) : Int × Int × Int × Int) = βs from rfl, hB, hbb, hβ] at hmb
    match Euc5Pos.n5_nat ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2, Euc5Pos.n5_nat βs.1 βs.2.1 βs.2.2.1 βs.2.2.2 with
    | ⟨r, hr⟩, ⟨s, hs⟩ =>
      refine ⟨r, hr, ?_⟩
      rw [hr, hs] at hmul
      rw [hs] at hmb
      -- hmb : N5 (n,0,0,0) = n * s ; hmul : N5 (X − n q) = r * s ; hq : N5 (X − n q) < n⁴
      have h4 : (M + 1) * s = ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) := by
        have e : Int.ofNat ((M + 1) * s) = Int.ofNat (((M + 1) * (M + 1)) * ((M + 1) * (M + 1))) := by
          show Int.ofNat (M + 1) * Int.ofNat s = (Int.ofNat (M + 1) * Int.ofNat (M + 1)) * (Int.ofNat (M + 1) * Int.ofNat (M + 1))
          rw [← hmb]
          show N5 (Int.ofNat (M + 1)) 0 0 0 = _
          unfold N5
          lib_int
        exact Int.ofNat.inj e
      have hlt : r * s < ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) := Euc5Near.nat_lt _ _ (by
        rw [show Int.ofNat (r * s) = Int.ofNat r * Int.ofNat s from rfl, ← hmul]
        exact hq)
      exact nat_mul_cancel r (M + 1) s (by rw [h4]; exact hlt)

end Euc5Div

#print axioms Euc5Div.scal
#print axioms Euc5Div.nat_mul_cancel
#print axioms Euc5Div.ediv5
