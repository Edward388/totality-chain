/-
  lib/D31.lean — T46 shared library (G1586): the coefficients of the weight-one cusp form of level 31,
  D = r₀ − r₁ (r₀ = #{x² + xy + 8y² = n}, r₁ = #{2x² + xy + 4y² = n}).

    hf, hf_two     halving on ℤ (hf (2s) = s), with lib's dv
    eig31          T_p D = (D(p)/2)·D  for every prime p
    D_mult         2·D(mn) = D(m)·D(n)  when no prime divides both m and n (m > 0)
    D_f0, D_f1     p = f₀(u, v) (p ≠ 31) ⇒ D(p) = 4;   p = f₁(u, v) (p ≠ 31) ⇒ D(p) = −2
    D_inert        (p/31) = −1 ⇒ D(p) = 0;     D_31: D(31) = 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta31
import lib.HeckeMultS

namespace LibD31
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibFormRam
  LibSplit31 LibPair31A LibPair31B LibPair31Small LibThetaGenus3 LibTheta31

def hf : Int → Int
  | Int.ofNat n => Int.ofNat (dv 2 n)
  | Int.negSucc n => -(Int.ofNat (dv 2 (n + 1)))

theorem hf_two : ∀ s : Int, hf (2 * s) = s
  | Int.ofNat k => by
    show hf (Int.ofNat (2 * k)) = Int.ofNat k
    show Int.ofNat (dv 2 (2 * k)) = Int.ofNat k
    rw [(md_unique (n := 2) (a := 2 * k) (q := k) (r := 0) (by decide) (by lib_nat)).2]
  | Int.negSucc k => by
    show hf (Int.negSucc (2 * k + 1)) = Int.negSucc k
    show -(Int.ofNat (dv 2 (2 * k + 1 + 1))) = Int.negSucc k
    rw [(md_unique (n := 2) (a := 2 * k + 1 + 1) (q := k + 1) (r := 0) (by decide) (by lib_nat)).2]
    rfl

def Dz (n : Nat) : Int := D f0 f1 n

theorem D_one : Dz 1 = 2 := by unfold Dz D; rw [RF0_one, RF1_one]; rfl

theorem eig31 {p : Nat} (hP : LibPrimePow.Prime p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (chi31 p) Dz n = hf (Dz p) * Dz n := by
  obtain ⟨s, hs⟩ := eigD f0_bound f1_bound f0_s f1_s hP (data31 p hP)
  have hp1 : Dz p = 2 * s := by
    have c := cusp31 hP 1
    rw [hs 1] at c
    have d1 : D f0 f1 1 = 2 := D_one
    rw [d1] at c
    show D f0 f1 p = 2 * s
    have : (2 : Int) * (D f0 f1 p) = 2 * (2 * s) := by
      rw [show (2 : Int) * (D f0 f1 p) = D f0 f1 p * 2 by lib_int, ← c]; lib_int
    exact LibHeckeMultS.cancel LibInt.intR LibInt.int_noZD (u := 2) (by decide) this
  rw [hp1, hf_two]; exact hs n

/-- **Multiplicativity.** 2·D(mn) = D(m)·D(n) for coprime m, n (m > 0). -/
theorem D_mult {m n : Nat} (hm : 0 < m) (hcop : ∀ q, LibPrimePow.Prime q → q ∣ m → ¬ q ∣ n) :
    2 * Dz (m * n) = Dz m * Dz n :=
  LibHeckeMultS.hecke_multS LibInt.intR LibInt.int_noZD chi31 (fun p => hf (Dz p)) 2 (by decide) Dz
    (fun q hq n => eig31 hq n) D_one hm hcop

theorem cI (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl

theorem nd1 {p : Nat} (hP : LibPrimePow.Prime p) : ¬ p ∣ 1 := fun h => by
  have := LibGcd.dvd_one' h; rw [this] at hP; exact Nat.lt_irrefl 1 hP.1

theorem D_splitP {p : Nat} (hP : LibPrimePow.Prime p) (P00 : FPair f0 f0 p) (P11 : FPair f1 f1 p) : Dz p = 4 := by
  have e0 := LibFormRel.split_ndvd P00 (nd1 hP)
  have e1 := LibFormRel.split_ndvd P11 (nd1 hP)
  rw [Nat.mul_one] at e0 e1
  unfold Dz D; rw [e0, e1, RF0_one, RF1_one]; rfl

theorem D_splitC {p : Nat} (hP : LibPrimePow.Prime p) (P01 : FPair f0 f1 p) (T : FTri f1 f0 f1 p) : Dz p = -2 := by
  have e0 := LibFormRel.split_ndvd P01 (nd1 hP)
  have e1 := LibFormRel3.split_ndvd T (nd1 hP)
  rw [Nat.mul_one] at e0 e1
  unfold Dz D; rw [e0, e1, RF0_one, RF1_one]; rfl

/-- p = x² + xy + 8y², p ≠ 31 ⇒ D(p) = 4. -/
theorem D_f0 {p : Nat} (hP : LibPrimePow.Prime p) (h31 : p ≠ 31) {u v : Int} (h : f0 u v = (p : Int)) : Dz p = 4 := by
  have n31 : ¬ IDv (p : Int) 31 := fun hd => by
    cases LibTheta31.P31.2 p (idv_natAbs hd) with
    | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
    | inr e => exact h31 e
  exact D_splitP hP (pair00 h hP.1 hP.2 n31) (pair11 h hP.1 hP.2 n31)

/-- p = 2x² + xy + 4y², p ≠ 31 ⇒ D(p) = −2. -/
theorem D_f1 {p : Nat} (hP : LibPrimePow.Prime p) (h31 : p ≠ 31) {u v : Int} (h : f1 u v = (p : Int)) : Dz p = -2 := by
  have n31 : ¬ IDv (p : Int) 31 := fun hd => by
    cases LibTheta31.P31.2 p (idv_natAbs hd) with
    | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
    | inr e => exact h31 e
  cases Nat.decEq p 2 with
  | isTrue e2 => subst e2; exact D_splitC hP pair01_2 trip_2
  | isFalse n2 =>
    have h2 : ¬ IDv (p : Int) 2 := fun hd => by
      cases LibSplit23.P2.2 p (idv_natAbs hd) with
      | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
      | inr e => exact n2 e
    exact D_splitC hP (pair01 h hP.1 hP.2 h2 n31) (trip h hP.1 hP.2 h2 n31)

/-- (p/31) = −1 ⇒ D(p) = 0. -/
theorem D_inert {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi31 p = -1) : Dz p = 0 := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have e0 := inert_zero hp0 f0_s (inert31_f0 hP hc) (nd1 hP)
  have e1 := inert_zero hp0 f1_s (inert31_f1 hP hc) (nd1 hP)
  rw [Nat.mul_one] at e0 e1
  unfold Dz D; rw [e0, e1]; rfl

theorem D_31 : Dz 31 = 2 := by
  have e0 := ram31_0 1
  have e1 := ram31_1 1
  rw [Nat.mul_one] at e0 e1
  unfold Dz D; rw [e0, e1, RF0_one, RF1_one]; rfl

end LibD31

#print axioms LibD31.hf_two
#print axioms LibD31.eig31
#print axioms LibD31.D_mult
#print axioms LibD31.D_f0
#print axioms LibD31.D_f1
#print axioms LibD31.D_inert
#print axioms LibD31.D_31

#print axioms LibD31.D_one
#print axioms LibD31.cI
#print axioms LibD31.nd1
#print axioms LibD31.D_splitP
#print axioms LibD31.D_splitC
