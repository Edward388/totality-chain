/-
  lang/Euc7Near — T49 (ℓ = 7, Euclid step 9): **every point of (1/n)ℤ[ζ_7] is near ℤ[ζ_7]**. For integers a_0..a_5
  and n = M + 1 there are integers q_i with N(a − nq) < n⁶, N the norm form N7(y·ȳ) (Euc7Form, Euc7Pos). Residues
  r_i = a_i mod n (ColCert10.ediv), the cut (Euc7Any.near7) with the seventh point moved to 0, 2·Tr = P < 6n²
  (Euc7Link.t7_pairs), and 8Tr³ − 216N = (2Tr)(2tr w²) + 12(2tr(u w²)) with both brackets sums of squares
  (Euc7Link.amgm_y, Euc7Form.w2_sq, Euc7Pos.pos_ident) give 216N < 8Tr³ + 1 ≤ 216n⁶.
    sh_form, rho7, sos7, half3, cube_lt, near7lat
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Euc7Any
import lang.Euc7Link
import lang.Euc5Near

namespace Euc7Near

theorem sh_form (n t a : Nat) : ∃ c : Int, Euc7Sort.sh n t a = Int.ofNat a - Int.ofNat n * c := by
  unfold Euc7Sort.sh
  cases Nat.decLe t a with
  | isTrue _ => exact ⟨1, by show Int.ofNat a - Int.ofNat n = Int.ofNat a - Int.ofNat n * 1; lib_int⟩
  | isFalse _ => exact ⟨0, by show Int.ofNat a = Int.ofNat a - Int.ofNat n * 0; lib_int⟩

theorem rho7 (M r : Nat) (a p c c6 S S6 : Int) (ha : a = Int.ofNat r + Int.ofNat (M + 1) * p)
    (hc : S = Int.ofNat r - Int.ofNat (M + 1) * c) (hc6 : S6 = Int.ofNat 0 - Int.ofNat (M + 1) * c6) :
    a - Int.ofNat (M + 1) * (p + c - c6) = S - S6 := by
  rw [ha, hc, hc6, show Int.ofNat 0 = (0 : Int) from rfl]
  lib_int

/-- A sum of 21 squared differences is a natural number. -/
theorem sos7 (x0 x1 x2 x3 x4 x5 x6 : Int) : ∃ m : Nat, (x1 - x0) * (x1 - x0) + (x2 - x0) * (x2 - x0) + (x2 - x1) * (x2 - x1) + (x3 - x0) * (x3 - x0) + (x3 - x1) * (x3 - x1) + (x3 - x2) * (x3 - x2) + (x4 - x0) * (x4 - x0) + (x4 - x1) * (x4 - x1) + (x4 - x2) * (x4 - x2) + (x4 - x3) * (x4 - x3) + (x5 - x0) * (x5 - x0) + (x5 - x1) * (x5 - x1) + (x5 - x2) * (x5 - x2) + (x5 - x3) * (x5 - x3) + (x5 - x4) * (x5 - x4) + (x6 - x0) * (x6 - x0) + (x6 - x1) * (x6 - x1) + (x6 - x2) * (x6 - x2) + (x6 - x3) * (x6 - x3) + (x6 - x4) * (x6 - x4) + (x6 - x5) * (x6 - x5) = Int.ofNat m :=
  match Euc5Ord.sq_nat (x1 - x0), Euc5Ord.sq_nat (x2 - x0), Euc5Ord.sq_nat (x2 - x1), Euc5Ord.sq_nat (x3 - x0), Euc5Ord.sq_nat (x3 - x1), Euc5Ord.sq_nat (x3 - x2), Euc5Ord.sq_nat (x4 - x0), Euc5Ord.sq_nat (x4 - x1), Euc5Ord.sq_nat (x4 - x2), Euc5Ord.sq_nat (x4 - x3), Euc5Ord.sq_nat (x5 - x0), Euc5Ord.sq_nat (x5 - x1), Euc5Ord.sq_nat (x5 - x2), Euc5Ord.sq_nat (x5 - x3), Euc5Ord.sq_nat (x5 - x4), Euc5Ord.sq_nat (x6 - x0), Euc5Ord.sq_nat (x6 - x1), Euc5Ord.sq_nat (x6 - x2), Euc5Ord.sq_nat (x6 - x3), Euc5Ord.sq_nat (x6 - x4), Euc5Ord.sq_nat (x6 - x5) with
  | ⟨m0, h0⟩, ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m4, h4⟩, ⟨m5, h5⟩, ⟨m6, h6⟩, ⟨m7, h7⟩, ⟨m8, h8⟩, ⟨m9, h9⟩, ⟨m10, h10⟩, ⟨m11, h11⟩, ⟨m12, h12⟩, ⟨m13, h13⟩, ⟨m14, h14⟩, ⟨m15, h15⟩, ⟨m16, h16⟩, ⟨m17, h17⟩, ⟨m18, h18⟩, ⟨m19, h19⟩, ⟨m20, h20⟩ => ⟨m0 * m0 + m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4 + m5 * m5 + m6 * m6 + m7 * m7 + m8 * m8 + m9 * m9 + m10 * m10 + m11 * m11 + m12 * m12 + m13 * m13 + m14 * m14 + m15 * m15 + m16 * m16 + m17 * m17 + m18 * m18 + m19 * m19 + m20 * m20, by
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
      rfl⟩

theorem half3 (t K : Nat) (h : 2 * t < 6 * K) : t < 3 * K :=
  match Nat.lt_or_ge t (3 * K) with
  | .inl h' => h'
  | .inr h' => absurd (Nat.lt_of_lt_of_le h (by
      rw [show 6 * K = 2 * (3 * K) by lib_nat]
      exact Nat.mul_le_mul_left 2 h')) (Nat.lt_irrefl (2 * t))

theorem cube_lt (D N : Nat) (h : D < N) : D * D * D < N * N * N :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by
    rw [← hk, show (D + 1 + k) * (D + 1 + k) * (D + 1 + k)
      = D * D * D + (k + 1) * ((D + 1 + k) * (D + 1 + k) + (D + 1 + k) * D + D * D) by lib_nat]
    have hp : 0 < D + 1 + k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ D) (Nat.le_add_right (D + 1) k)
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ k)
      (Nat.lt_of_lt_of_le (Nat.mul_pos hp hp)
        (Nat.le_trans (Nat.le_add_right ((D + 1 + k) * (D + 1 + k)) ((D + 1 + k) * D)) (Nat.le_add_right _ (D * D)))))

/-- **Nearest lattice point at ℓ = 7**: N(a − n q) < n⁶. -/
theorem near7lat (M : Nat) (a0 a1 a2 a3 a4 a5 : Int) : ∃ q0 q1 q2 q3 q4 q5 : Int,
    Euc7Form.N7
      (Euc7Pos.A7 (a0 - Int.ofNat (M + 1) * q0) (a1 - Int.ofNat (M + 1) * q1) (a2 - Int.ofNat (M + 1) * q2) (a3 - Int.ofNat (M + 1) * q3) (a4 - Int.ofNat (M + 1) * q4) (a5 - Int.ofNat (M + 1) * q5))
      (Euc7Pos.B7 (a0 - Int.ofNat (M + 1) * q0) (a1 - Int.ofNat (M + 1) * q1) (a2 - Int.ofNat (M + 1) * q2) (a3 - Int.ofNat (M + 1) * q3) (a4 - Int.ofNat (M + 1) * q4) (a5 - Int.ofNat (M + 1) * q5))
      (Euc7Pos.C7 (a0 - Int.ofNat (M + 1) * q0) (a1 - Int.ofNat (M + 1) * q1) (a2 - Int.ofNat (M + 1) * q2) (a3 - Int.ofNat (M + 1) * q3) (a4 - Int.ofNat (M + 1) * q4) (a5 - Int.ofNat (M + 1) * q5))
      < Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) := by
  obtain ⟨p0, r0, s0, hr0, ha0⟩ := ColCert10.ediv M a0
  obtain ⟨p1, r1, s1, hr1, ha1⟩ := ColCert10.ediv M a1
  obtain ⟨p2, r2, s2, hr2, ha2⟩ := ColCert10.ediv M a2
  obtain ⟨p3, r3, s3, hr3, ha3⟩ := ColCert10.ediv M a3
  obtain ⟨p4, r4, s4, hr4, ha4⟩ := ColCert10.ediv M a4
  obtain ⟨p5, r5, s5, hr5, ha5⟩ := ColCert10.ediv M a5
  obtain ⟨t, P, hP, hPlt⟩ := Euc7Any.near7 (M + 1) r0 r1 r2 r3 r4 r5 (Euc5Near.rlt M r0 s0 hr0) (Euc5Near.rlt M r1 s1 hr1) (Euc5Near.rlt M r2 s2 hr2) (Euc5Near.rlt M r3 s3 hr3) (Euc5Near.rlt M r4 s4 hr4) (Euc5Near.rlt M r5 s5 hr5) (Nat.zero_lt_succ M)
  obtain ⟨c0, hc0⟩ := sh_form (M + 1) t r0
  obtain ⟨c1, hc1⟩ := sh_form (M + 1) t r1
  obtain ⟨c2, hc2⟩ := sh_form (M + 1) t r2
  obtain ⟨c3, hc3⟩ := sh_form (M + 1) t r3
  obtain ⟨c4, hc4⟩ := sh_form (M + 1) t r4
  obtain ⟨c5, hc5⟩ := sh_form (M + 1) t r5
  obtain ⟨c6, hc6⟩ := sh_form (M + 1) t 0
  refine ⟨p0 + c0 - c6, p1 + c1 - c6, p2 + c2 - c6, p3 + c3 - c6, p4 + c4 - c6, p5 + c5 - c6, ?_⟩
  rw [rho7 M r0 a0 p0 c0 c6 _ _ ha0 hc0 hc6, rho7 M r1 a1 p1 c1 c6 _ _ ha1 hc1 hc6, rho7 M r2 a2 p2 c2 c6 _ _ ha2 hc2 hc6, rho7 M r3 a3 p3 c3 c6 _ _ ha3 hc3 hc6, rho7 M r4 a4 p4 c4 c6 _ _ ha4 hc4 hc6, rho7 M r5 a5 p5 c5 c6 _ _ ha5 hc5 hc6]
  rw [Euc7PS.ps7] at hP
  generalize Euc7Sort.sh (M + 1) t r0 = R0 at hP ⊢
  generalize Euc7Sort.sh (M + 1) t r1 = R1 at hP ⊢
  generalize Euc7Sort.sh (M + 1) t r2 = R2 at hP ⊢
  generalize Euc7Sort.sh (M + 1) t r3 = R3 at hP ⊢
  generalize Euc7Sort.sh (M + 1) t r4 = R4 at hP ⊢
  generalize Euc7Sort.sh (M + 1) t r5 = R5 at hP ⊢
  generalize Euc7Sort.sh (M + 1) t 0 = R6 at hP ⊢
  have h2T : 2 * Euc7Form.Tr7 (Euc7Pos.A7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.B7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.C7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) = Int.ofNat P := by
    rw [Euc7Link.t7_pairs, ← hP]
    lib_int
  obtain ⟨t', hTt, h2t⟩ := Euc5Near.two_t _ P h2T
  have ht' : t' < 3 * ((M + 1) * (M + 1)) := half3 t' _ (by rw [h2t]; exact hPlt)
  obtain ⟨W, hW⟩ : ∃ W : Nat, 2 * Euc7Form.W2 (Euc7Pos.B7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.C7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) = Int.ofNat W := by
    rw [Euc7Form.w2_sq]
    obtain ⟨m1, e1⟩ := Euc5Ord.sq_nat ((Euc7Pos.B7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) - (Euc7Pos.C7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)))
    obtain ⟨m2, e2⟩ := Euc5Ord.sq_nat (Euc7Pos.B7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6))
    obtain ⟨m3, e3⟩ := Euc5Ord.sq_nat (Euc7Pos.C7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6))
    exact ⟨2 * (7 * (m1 * m1 + m2 * m2 + m3 * m3)), by rw [e1, e2, e3]; rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Nat, 2 * Euc7Form.UW2 (Euc7Pos.A7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.B7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.C7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) = Int.ofNat U := by
    rw [Euc7Link.uw2_pairs, Euc7Pos.pos_ident]
    exact sos7 _ _ _ _ _ _ 0
  have hA := Euc7Link.amgm_y (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)
  rw [h2T, hW, hU, hTt] at hA
  obtain ⟨k0, hk0⟩ := Nat.le.dest (cube_lt t' _ ht')
  have hk : 8 * (t' * t' * t') + 1 + (7 + 8 * k0)
      = 8 * (3 * ((M + 1) * (M + 1)) * (3 * ((M + 1) * (M + 1))) * (3 * ((M + 1) * (M + 1)))) := by
    rw [← hk0]
    lib_nat
  apply Euc5Case.cancel 215 _ _ (P * W + 12 * U + (7 + 8 * k0))
  have hk' : Int.ofNat (8 * (t' * t' * t') + 1 + (7 + 8 * k0))
      = Int.ofNat (8 * (3 * ((M + 1) * (M + 1)) * (3 * ((M + 1) * (M + 1))) * (3 * ((M + 1) * (M + 1))))) :=
    congrArg Int.ofNat hk
  generalize Euc7Form.N7 (Euc7Pos.A7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.B7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) (Euc7Pos.C7 (R0 - R6) (R1 - R6) (R2 - R6) (R3 - R6) (R4 - R6) (R5 - R6)) = Nn at hA ⊢
  show (215 + 1) * (Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1)) = (215 + 1) * Nn + 1 + (Int.ofNat P * Int.ofNat W + 12 * Int.ofNat U + Int.ofNat (7 + 8 * k0))
  have e8 : 8 * (Int.ofNat t' * Int.ofNat t' * Int.ofNat t') + 1 + Int.ofNat (7 + 8 * k0)
      = 216 * (Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1)) := by
    show Int.ofNat (8 * (t' * t' * t') + 1 + (7 + 8 * k0)) = _
    rw [hk']
    show 8 * (3 * (Int.ofNat (M + 1) * Int.ofNat (M + 1)) * (3 * (Int.ofNat (M + 1) * Int.ofNat (M + 1))) * (3 * (Int.ofNat (M + 1) * Int.ofNat (M + 1)))) = _
    lib_int
  have e9 : 8 * (Int.ofNat t' * Int.ofNat t' * Int.ofNat t') = 216 * Nn + (Int.ofNat P * Int.ofNat W + 12 * Int.ofNat U) := by
    rw [← hA]
    lib_int
  rw [e9] at e8
  rw [show (215 + 1 : Int) = 216 from rfl, ← e8]
  lib_int

end Euc7Near

#print axioms Euc7Near.sh_form
#print axioms Euc7Near.rho7
#print axioms Euc7Near.sos7
#print axioms Euc7Near.half3
#print axioms Euc7Near.cube_lt
#print axioms Euc7Near.near7lat
