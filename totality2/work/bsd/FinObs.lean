/-
  bsd/FinObs.lean — T39 (goal G289f-4h-5d, final step): the classes (1, d) of E_N, N natural, are excluded by a local
  obstruction (bsd/Assemble3 is the case N = 42486). For integers with
      X = U²,  X − NT² = d·V²,  Y² = X(X − NT²)(X + NT²),  u·X + v·T = 1,  X ≠ 0,  X − NT² ≠ 0:
    sign_obsN     d = −D (D ≥ 0)  ⇒  X(X − NT²)(X + NT²) = 0
    p_ndvd_one    p ≥ 2, p ∣ U and p ∣ T contradict u·X + v·T = 1
    fin_gen       if every W with U² − NT² = dV², d(U² + NT²) = W² forces p ∣ U and p ∣ T for some p ≥ 2: False
    fin_neg       d = −D: False
  Lean 4 core plus bsd/Assemble3 (isq_dvd), bsd/SqRes.
-/
import bsd.Assemble3

set_option maxRecDepth 100000

namespace FinObs
open LibGcd LibInt SqRes Assemble3

theorem sign_obsN (N : Nat) (X Z Y U V : Int) (D : Nat) (hX : X = U * U)
    (hXm : X - Int.ofNat N * (Z * Z) = -Int.ofNat D * (V * V))
    (h : Y * Y = X * ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z)))) :
    X * ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z))) = 0 := by
  obtain ⟨un, hu⟩ := pm_exists U
  obtain ⟨vn, hv⟩ := pm_exists V
  obtain ⟨zn, hz⟩ := pm_exists Z
  obtain ⟨yn, hy⟩ := pm_exists Y
  have eU := pm_sq hu
  have eV := pm_sq hv
  have eZ := pm_sq hz
  have hXp : X + Int.ofNat N * (Z * Z) = Int.ofNat (un * un + N * (zn * zn)) := by
    rw [hX, eU, eZ]; lib_int
  have e : Int.ofNat (yn * yn) = -Int.ofNat (un * un * (D * (vn * vn) * (un * un + N * (zn * zn)))) := by
    rw [← pm_sq hy, h, hXp, hXm, hX, eU, eV]; lib_int
  obtain ⟨e1, _⟩ := neg_zero e
  rw [← h, pm_sq hy, e1]; rfl

theorem two_le_ne (p : Nat) (hp : 2 ≤ p) (k : Int) (e : (1 : Int) = Int.ofNat p * k) : False := by
  obtain ⟨kn, hk⟩ := pm_exists k
  have h2 : PM (Int.ofNat p * k) (p * kn) := pm_mul (Or.inl rfl) hk
  rw [← e] at h2
  have e2 : 1 = p * kn := pm_unique (Or.inl rfl) h2
  cases p with
  | zero => exact Nat.not_succ_le_zero 1 hp
  | succ p1 =>
    cases p1 with
    | zero => exact Nat.not_succ_le_self 1 hp
    | succ p2 =>
      cases kn with
      | zero => exact Nat.noConfusion e2
      | succ k' => exact Nat.noConfusion (Nat.succ.inj e2)

theorem p_ndvd_one (p : Nat) (hp : 2 ≤ p) (X T u v U : Int) (hX : X = U * U) (huv : u * X + v * T = 1)
    (h : IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T) : False := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have e : (1 : Int) = Int.ofNat p * (u * a * U + v * b) :=
    calc (1 : Int) = u * X + v * T := huv.symm
      _ = u * (U * U) + v * (Int.ofNat p * b) := by rw [hX, hb]
      _ = u * ((Int.ofNat p * a) * U) + v * (Int.ofNat p * b) := by
          rw [show U * U = (Int.ofNat p * a) * U from congrArg (· * U) ha]
      _ = Int.ofNat p * (u * a * U + v * b) := by lib_int
  exact two_le_ne p hp _ e

/-- **A local obstruction at some prime excludes the class (1, d).** -/
theorem fin_gen (N : Nat) (d X T Y u v U V : Int) (hX : X = U * U)
    (hXm : X - Int.ofNat N * (T * T) = d * (V * V))
    (hY : Y * Y = X * ((X - Int.ofNat N * (T * T)) * (X + Int.ofNat N * (T * T)))) (huv : u * X + v * T = 1)
    (h0 : X ≠ 0) (h1 : X - Int.ofNat N * (T * T) ≠ 0)
    (hobs : ∀ W : Int, U * U - Int.ofNat N * (T * T) = d * (V * V) → d * (U * U + Int.ofNat N * (T * T)) = W * W →
      ∃ p : Nat, 2 ≤ p ∧ IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T) : False := by
  have hU : U ≠ 0 := fun h => h0 (by rw [hX, h] <;> lib_int)
  have hV : V ≠ 0 := fun h => h1 (by rw [hXm, h] <;> lib_int)
  have e : Y * Y = (U * V) * (U * V) * (d * (U * U + Int.ofNat N * (T * T))) := by
    rw [hY, hXm, hX]; lib_int
  obtain ⟨W, _, hW⟩ := isq_dvd (U * V) Y _ (SqClass.mul_ne_zero' hU hV) e
  have e1 : U * U - Int.ofNat N * (T * T) = d * (V * V) := by rw [← hX]; exact hXm
  obtain ⟨p, hp, hd⟩ := hobs W e1 hW.symm
  exact p_ndvd_one p hp X T u v U hX huv hd

/-- **The sign obstruction excludes the classes (1, −D).** -/
theorem fin_neg (N D : Nat) (X T Y U V : Int) (hX : X = U * U)
    (hXm : X - Int.ofNat N * (T * T) = -Int.ofNat D * (V * V))
    (hY : Y * Y = X * ((X - Int.ofNat N * (T * T)) * (X + Int.ofNat N * (T * T))))
    (h0 : X ≠ 0) (h1 : X - Int.ofNat N * (T * T) ≠ 0) (h2 : X + Int.ofNat N * (T * T) ≠ 0) : False :=
  SqClass.mul_ne_zero' h0 (SqClass.mul_ne_zero' h1 h2) (sign_obsN N X T Y U V D hX hXm hY)

end FinObs

#print axioms FinObs.sign_obsN
#print axioms FinObs.two_le_ne
#print axioms FinObs.p_ndvd_one
#print axioms FinObs.fin_gen
#print axioms FinObs.fin_neg
