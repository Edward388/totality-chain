/-
  lang/Euc5Near — T49 (general α at ℓ = 5, step 10): **every point of (1/n)ℤ[ζ_5] is near ℤ[ζ_5]**. For integers
  a_0..a_3 and n = M + 1 there are integers q_i with N5(a − n q) < n⁴, where N5 is the norm form of ℤ[ζ_5] in the
  basis 1, ζ, ζ², ζ³ (Euc5Form). Residues r_i = a_i mod n, the cut (Euc5Cut) gives shifts with PS < 4n²,
  2T5 = PS (Euc5Link.t5_shift), and T5² − 4N5 = 5R5² (Euc5Form.n5_ident) gives 4N5 ≤ T5² < 4n⁴.
    nat_lt, two_t, ps_nat, half_lt, fin, near
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Euc5Cut
import lang.Euc5Ord
import lang.ColCert10

namespace Euc5Near

open Euc5Form Euc5Link Euc5Case

theorem nat_lt (a b : Nat) (h : Int.ofNat a < Int.ofNat b) : a < b := by
  have h' : Int.NonNeg (Int.ofNat b - (Int.ofNat a + 1)) := h
  generalize hD : Int.ofNat b - (Int.ofNat a + 1) = D at h'
  cases h' with
  | mk k =>
    have e : Int.ofNat b = Int.ofNat (a + 1 + k) := by
      show Int.ofNat b = Int.ofNat a + 1 + Int.ofNat k
      rw [← hD]
      lib_int
    exact Nat.le.intro (Int.ofNat.inj e).symm

theorem two_t (T : Int) (P : Nat) (h : 2 * T = Int.ofNat P) : ∃ t, T = Int.ofNat t ∧ 2 * t = P := by
  cases T with
  | ofNat t => exact ⟨t, rfl, Int.ofNat.inj (show Int.ofNat (2 * t) = Int.ofNat P from h)⟩
  | negSucc d => exact Int.noConfusion ((show Int.ofNat P = Int.negSucc (2 * d + 1) from h.symm))

theorem ps_nat (r0 r1 r2 r3 r4 : Int) : ∃ P : Nat, PS r0 r1 r2 r3 r4 = Int.ofNat P := by
  unfold PS
  match Euc5Ord.sq_nat (r0 - r1), Euc5Ord.sq_nat (r0 - r2), Euc5Ord.sq_nat (r0 - r3), Euc5Ord.sq_nat (r0 - r4),
    Euc5Ord.sq_nat (r1 - r2), Euc5Ord.sq_nat (r1 - r3), Euc5Ord.sq_nat (r1 - r4), Euc5Ord.sq_nat (r2 - r3),
    Euc5Ord.sq_nat (r2 - r4), Euc5Ord.sq_nat (r3 - r4) with
  | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m4, h4⟩, ⟨m5, h5⟩, ⟨m6, h6⟩, ⟨m7, h7⟩, ⟨m8, h8⟩, ⟨m9, h9⟩, ⟨m10, h10⟩ =>
    exact ⟨m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4 + m5 * m5 + m6 * m6 + m7 * m7 + m8 * m8 + m9 * m9 + m10 * m10, by
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      rfl⟩

theorem half_lt (t K : Nat) (h : 2 * t < 4 * K) : t < 2 * K :=
  match Nat.lt_or_ge t (2 * K) with
  | .inl h' => h'
  | .inr h' => absurd (Nat.lt_of_lt_of_le h (by
      rw [show 4 * K = 2 * (2 * K) by lib_nat]
      exact Nat.mul_le_mul_left 2 h')) (Nat.lt_irrefl (2 * t))

theorem fin (T N4 Nn R2 Kp : Int) (hI : T * T - 4 * Nn = 5 * R2) (hk : T * T + 1 + Kp = 4 * N4) :
    4 * N4 = 4 * Nn + 1 + (5 * R2 + Kp) := by
  have e : T * T = 4 * Nn + 5 * R2 := by rw [← hI]; lib_int
  rw [← hk, e]
  lib_int

theorem rho (M r k k4 : Nat) (a p : Int) (ha : a = Int.ofNat r + Int.ofNat (M + 1) * p) :
    a - Int.ofNat (M + 1) * (p - Int.ofNat k + Int.ofNat k4)
      = Int.ofNat (r + k * (M + 1)) - Int.ofNat (0 + k4 * (M + 1)) := by
  rw [ha]
  show Int.ofNat r + Int.ofNat (M + 1) * p - Int.ofNat (M + 1) * (p - Int.ofNat k + Int.ofNat k4)
    = Int.ofNat r + Int.ofNat k * Int.ofNat (M + 1) - (0 + Int.ofNat k4 * Int.ofNat (M + 1))
  lib_int

theorem rlt (M r s : Nat) (h : r + s = M) : r < M + 1 := Nat.lt_succ_of_le (Nat.le.intro h)

/-- **Nearest lattice point at ℓ = 5**: N5(a − n q) < n⁴. -/
theorem near (M : Nat) (a0 a1 a2 a3 : Int) : ∃ q0 q1 q2 q3 : Int,
    N5 (a0 - Int.ofNat (M + 1) * q0) (a1 - Int.ofNat (M + 1) * q1) (a2 - Int.ofNat (M + 1) * q2)
      (a3 - Int.ofNat (M + 1) * q3)
      < (Int.ofNat (M + 1) * Int.ofNat (M + 1)) * (Int.ofNat (M + 1) * Int.ofNat (M + 1)) :=
  match ColCert10.ediv M a0, ColCert10.ediv M a1, ColCert10.ediv M a2, ColCert10.ediv M a3 with
  | ⟨p0, r0, s0, hr0, ha0⟩, ⟨p1, r1, s1, hr1, ha1⟩, ⟨p2, r2, s2, hr2, ha2⟩, ⟨p3, r3, s3, hr3, ha3⟩ =>
    match Euc5Cut.euc5_cut (M + 1) r0 r1 r2 r3 (rlt M r0 s0 hr0) (rlt M r1 s1 hr1) (rlt M r2 s2 hr2)
        (rlt M r3 s3 hr3) with
    | ⟨k0, k1, k2, k3, k4, _, _, _, _, _, P⟩ => by
      refine ⟨p0 - Int.ofNat k0 + Int.ofNat k4, p1 - Int.ofNat k1 + Int.ofNat k4, p2 - Int.ofNat k2 + Int.ofNat k4,
        p3 - Int.ofNat k3 + Int.ofNat k4, ?_⟩
      rw [rho M r0 k0 k4 a0 p0 ha0, rho M r1 k1 k4 a1 p1 ha1, rho M r2 k2 k4 a2 p2 ha2, rho M r3 k3 k4 a3 p3 ha3]
      generalize Int.ofNat (r0 + k0 * (M + 1)) = R0 at P ⊢
      generalize Int.ofNat (r1 + k1 * (M + 1)) = R1 at P ⊢
      generalize Int.ofNat (r2 + k2 * (M + 1)) = R2 at P ⊢
      generalize Int.ofNat (r3 + k3 * (M + 1)) = R3 at P ⊢
      generalize Int.ofNat (0 + k4 * (M + 1)) = R4 at P ⊢
      match ps_nat R0 R1 R2 R3 R4 with
      | ⟨Q, hQ⟩ =>
        match two_t (T5 (R0 - R4) (R1 - R4) (R2 - R4) (R3 - R4)) Q ((t5_shift R0 R1 R2 R3 R4).trans hQ) with
        | ⟨t, hTt, h2t⟩ =>
          have hlt : Q < 4 * ((M + 1) * (M + 1)) := nat_lt Q _ (by rw [← hQ]; exact P)
          have ht : t < 2 * ((M + 1) * (M + 1)) := half_lt t _ (by rw [h2t]; exact hlt)
          match Nat.le.dest (Euc5Perm.sq_lt t _ ht), Euc5Ord.sq_nat (R5 (R0 - R4) (R1 - R4) (R2 - R4) (R3 - R4)) with
          | ⟨k', hk'⟩, ⟨m, hm⟩ =>
            have hI := n5_ident (R0 - R4) (R1 - R4) (R2 - R4) (R3 - R4)
            rw [hTt, hm] at hI
            have hk : Int.ofNat t * Int.ofNat t + 1 + Int.ofNat k'
                = 4 * ((Int.ofNat (M + 1) * Int.ofNat (M + 1)) * (Int.ofNat (M + 1) * Int.ofNat (M + 1))) :=
              congrArg Int.ofNat (hk'.trans (show 2 * ((M + 1) * (M + 1)) * (2 * ((M + 1) * (M + 1)))
                = 4 * (((M + 1) * (M + 1)) * ((M + 1) * (M + 1))) by lib_nat))
            apply Euc5Case.cancel 3 _ _ (5 * (m * m) + k')
            exact fin (Int.ofNat t) _ _ (Int.ofNat (m * m)) (Int.ofNat k') hI hk

end Euc5Near

#print axioms Euc5Near.nat_lt
#print axioms Euc5Near.two_t
#print axioms Euc5Near.ps_nat
#print axioms Euc5Near.half_lt
#print axioms Euc5Near.fin
#print axioms Euc5Near.rho
#print axioms Euc5Near.rlt
#print axioms Euc5Near.near
