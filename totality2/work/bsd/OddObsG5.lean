/-
  bsd/OddObsG5.lean — T39 (goal G289f-4h-8a, tool): the odd-prime case p ∣ a, p ∣ n, p ∤ d through the third conic
  x + n − (x − n) = 2n. From e1 : (p·a₁)U² − (p·n₁)T² = dV² and e2 : (p·a₁)²d·U² + (p·a₁)d(p·n₁)·T² = W²:
      W² = p·(a₁d²V² + 2p·a₁dn₁T²)  ⇒  p ∣ W,  then p ∣ V (a₁d² a unit),  W₁² ≡ 2a₁dn₁·T² (mod p),
  and if 2a₁dn₁ is a non-residue, p ∣ W₁ and p ∣ T, finally p ∣ U (a₁ a unit).
    case_pan3, case_pand3 (the same with p ∣ d as well)
  Lean 4 core plus bsd/OddObsG4.
-/
import bsd.OddObsG4

namespace OddObsG5
open LibGcd LibInt SqRes Res97b Adic2 OddObs

theorem case_pan3 (p vc nc uc : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (tv : tab1 p vc = true)
    (ht : tabQ p 1 nc = true) (tu : tab1 p uc = true) (a1 n1 d : Int)
    (h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1)) (hvc : IDv (Int.ofNat p) (Int.ofNat vc - a1 * d * d))
    (hnc : IDv (Int.ofNat p) (Int.ofNat nc - -(2 * a1 * d * n1))) (huc : IDv (Int.ofNat p) (Int.ofNat uc - a1))
    (U V W T : Int)
    (e1 : (Int.ofNat p * a1) * (U * U) - (Int.ofNat p * n1) * (T * T) = d * (V * V))
    (e2 : ((Int.ofNat p * a1) * (Int.ofNat p * a1) * d) * (U * U)
      + ((Int.ofNat p * a1) * d * (Int.ofNat p * n1)) * (T * T) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T := by
  have hp0 := ofNat_ne p hp
  have e3 : (Int.ofNat p * a1) * (U * U) = d * (V * V) + (Int.ofNat p * n1) * (T * T) := by
    rw [← e1]; lib_int
  have eW : W * W = Int.ofNat p * (a1 * d * d * (V * V) + Int.ofNat p * (2 * a1 * d * n1 * (T * T))) := by
    rw [← e2]
    have r : ((Int.ofNat p * a1) * (Int.ofNat p * a1) * d) * (U * U)
        + ((Int.ofNat p * a1) * d * (Int.ofNat p * n1)) * (T * T)
        = (Int.ofNat p * a1) * d * ((Int.ofNat p * a1) * (U * U))
          + ((Int.ofNat p * a1) * d * (Int.ofNat p * n1)) * (T * T) := by lib_int
    rw [r, e3]; lib_int
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1 ⟨a1 * d * d * (V * V) + Int.ofNat p * (2 * a1 * d * n1 * (T * T)), by rw [eW]; lib_int⟩
  obtain ⟨W1, eW1⟩ := hW
  have e4 : Int.ofNat p * (Int.ofNat p * (W1 * W1))
      = Int.ofNat p * (a1 * d * d * (V * V) + Int.ofNat p * (2 * a1 * d * n1 * (T * T))) := by
    rw [← eW, eW1]; lib_int
  have e5 := CopReduce.int_cancel hp0 e4
  have hV : IDv (Int.ofNat p) V := by
    refine zero1 p vc hp tv (a1 * d * d) V hvc ⟨W1 * W1 - 2 * a1 * d * n1 * (T * T), ?_⟩
    have r : a1 * d * d * (V * V)
        = Int.ofNat p * (W1 * W1) - Int.ofNat p * (2 * a1 * d * n1 * (T * T)) := by rw [e5]; lib_int
    rw [r]; lib_int
  obtain ⟨V1, eV⟩ := hV
  have e6 : Int.ofNat p * (W1 * W1)
      = Int.ofNat p * (Int.ofNat p * (a1 * d * d * (V1 * V1)) + 2 * a1 * d * n1 * (T * T)) := by
    rw [e5, eV]; lib_int
  have e7 := CopReduce.int_cancel hp0 e6
  have ha := aniso p 1 nc hp ht 1 (-(2 * a1 * d * n1)) W1 T h1 hnc
    ⟨a1 * d * d * (V1 * V1), by rw [e7]; lib_int⟩
  obtain ⟨_, hT⟩ := ha
  obtain ⟨T1, eT⟩ := hT
  have e8 : Int.ofNat p * (a1 * (U * U))
      = Int.ofNat p * (Int.ofNat p * (d * (V1 * V1) + Int.ofNat p * (n1 * (T1 * T1)))) := by
    have e3' := e3
    rw [eV, eT] at e3'
    have r : Int.ofNat p * (a1 * (U * U)) = (Int.ofNat p * a1) * (U * U) := by lib_int
    rw [r, e3']; lib_int
  have e9 := CopReduce.int_cancel hp0 e8
  exact ⟨zero1 p uc hp tu a1 U huc ⟨d * (V1 * V1) + Int.ofNat p * (n1 * (T1 * T1)), e9⟩, ⟨T1, eT⟩⟩

/-- p ∣ a, n, d through the third conic: W² = p³·a₁d₁(d₁V² + 2n₁T²), so p² ∣ W and, if (a₁d₁²)v² + (2a₁d₁n₁)t² is
anisotropic modulo p, p ∣ V and p ∣ T, then p ∣ U. -/
theorem case_pand3 (p ac nc uc : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (ht : tabQ p ac nc = true)
    (tu : tab1 p uc = true) (a1 n1 d1 : Int)
    (h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1)) (hac : IDv (Int.ofNat p) (Int.ofNat ac - a1 * d1 * d1))
    (hnc : IDv (Int.ofNat p) (Int.ofNat nc - 2 * a1 * d1 * n1)) (huc : IDv (Int.ofNat p) (Int.ofNat uc - a1))
    (U V W T : Int)
    (e1 : (Int.ofNat p * a1) * (U * U) - (Int.ofNat p * n1) * (T * T) = (Int.ofNat p * d1) * (V * V))
    (e2 : ((Int.ofNat p * a1) * (Int.ofNat p * a1) * (Int.ofNat p * d1)) * (U * U)
      + ((Int.ofNat p * a1) * (Int.ofNat p * d1) * (Int.ofNat p * n1)) * (T * T) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T := by
  have hp0 := ofNat_ne p hp
  have e3 : (Int.ofNat p * a1) * (U * U) = (Int.ofNat p * d1) * (V * V) + (Int.ofNat p * n1) * (T * T) := by
    rw [← e1]; lib_int
  have eW : W * W = Int.ofNat p * (Int.ofNat p * (Int.ofNat p *
      (a1 * d1 * d1 * (V * V) + 2 * a1 * d1 * n1 * (T * T)))) := by
    rw [← e2]
    have r : ((Int.ofNat p * a1) * (Int.ofNat p * a1) * (Int.ofNat p * d1)) * (U * U)
        + ((Int.ofNat p * a1) * (Int.ofNat p * d1) * (Int.ofNat p * n1)) * (T * T)
        = (Int.ofNat p * a1) * (Int.ofNat p * d1) * ((Int.ofNat p * a1) * (U * U))
          + ((Int.ofNat p * a1) * (Int.ofNat p * d1) * (Int.ofNat p * n1)) * (T * T) := by lib_int
    rw [r, e3]; lib_int
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1 ⟨Int.ofNat p * (Int.ofNat p * (a1 * d1 * d1 * (V * V) + 2 * a1 * d1 * n1 * (T * T))), by
      rw [eW]; lib_int⟩
  obtain ⟨W1, eW1⟩ := hW
  have e4 : Int.ofNat p * (Int.ofNat p * (Int.ofNat p * (a1 * d1 * d1 * (V * V) + 2 * a1 * d1 * n1 * (T * T))))
      = Int.ofNat p * (Int.ofNat p * (W1 * W1)) := by
    rw [← eW, eW1]; lib_int
  have e5 := CopReduce.int_cancel hp0 (CopReduce.int_cancel hp0 e4)
  have hW1 : IDv (Int.ofNat p) W1 :=
    zero1 p 1 hp t1 1 W1 h1 ⟨a1 * d1 * d1 * (V * V) + 2 * a1 * d1 * n1 * (T * T), by rw [← e5]; lib_int⟩
  obtain ⟨W2, eW2⟩ := hW1
  have e6 : Int.ofNat p * (a1 * d1 * d1 * (V * V) + 2 * a1 * d1 * n1 * (T * T))
      = Int.ofNat p * (Int.ofNat p * (W2 * W2)) := by
    rw [e5, eW2]; lib_int
  have e7 := CopReduce.int_cancel hp0 e6
  obtain ⟨hV, hT⟩ := aniso p ac nc hp ht (a1 * d1 * d1) (2 * a1 * d1 * n1) V T hac hnc ⟨W2 * W2, e7⟩
  obtain ⟨V1, eV⟩ := hV
  obtain ⟨T1, eT⟩ := hT
  have e8 : Int.ofNat p * (a1 * (U * U))
      = Int.ofNat p * (Int.ofNat p * (Int.ofNat p * (d1 * (V1 * V1) + n1 * (T1 * T1)))) := by
    have e3' := e3
    rw [eV, eT] at e3'
    have r : Int.ofNat p * (a1 * (U * U)) = (Int.ofNat p * a1) * (U * U) := by lib_int
    rw [r, e3']; lib_int
  have e9 := CopReduce.int_cancel hp0 e8
  exact ⟨zero1 p uc hp tu a1 U huc ⟨Int.ofNat p * (d1 * (V1 * V1) + n1 * (T1 * T1)), e9⟩, ⟨T1, eT⟩⟩

end OddObsG5

#print axioms OddObsG5.case_pan3
#print axioms OddObsG5.case_pand3
