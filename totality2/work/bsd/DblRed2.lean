/-
  bsd/DblRed2.lean — T39 goal G906a4-3d2c′: the doubling height bound in the form the descent uses. For
  R = (u/d², v/d³) (s·u + t·d = 1, v² = u(u² − n²d⁴)) the doubling formula is x(2R) = (N/(2vd))², N = u² + n²d⁴.
  Write the square root in lowest terms, N/(2vd) = A/B (A·(2vd) = N·B, sA·A + tB·B = 1, A ≥ 0, A, B ≠ 0); then
  x(2R) = A²/B² in lowest terms, the cancelled factor k (N = k·A, 2vd = k·B) divides 8n⁴ (bsd/GcdDbl), and
      u² ≤ 8n⁴·A,    d⁴ ≤ 8n⁴·A (1 ≤ n²),      A² = numerator of x(2R)
  — so H(R)⁴ ≤ (8n⁴)²·H(2R). (bsd/DblRed treated x(2R) as N/(2vd)²; this file is the correct square-root form.)
    cross_lin, red_lin, dbl_lin_u, dbl_lin_d
  Lean 4 core plus bsd/DblRed, bsd/GcdDbl.
-/
import bsd.DblRed
import bsd.GcdDbl

namespace DblRed2
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem cross_lin (A B W N s t : Int) (hc : s * A + t * B = 1) (h : A * W = N * B) : IDv B W ∧ IDv A N := by
  constructor
  · have hd : IDv B (A * W) := ⟨N, by rw [h]; lib_int⟩
    exact TorInt.gauss_l B A W t s (by rw [show t * B + s * A = s * A + t * B by lib_int]; exact hc) hd
  · have hd : IDv A (B * N) := ⟨W, by rw [show B * N = N * B by lib_int, ← h]⟩
    exact TorInt.gauss_l A B N s t hc hd

theorem ab_ne (A B : Int) (hA0 : A ≠ 0) (hB0 : B ≠ 0) : A * B ≠ 0 := fun e =>
  match int_noZD A B e with
  | Or.inl h => hA0 h
  | Or.inr h => hB0 h

/-- The cancelled factor: N = k·A, k ∣ W, k ≥ 0. -/
theorem red_lin (A B sA tB W N : Int) (hP : sA * A + tB * B = 1) (hAn : NN A) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hNn : NN N) (hx : A * W = N * B) :
    ∃ k : Int, N = k * A ∧ IDv k W ∧ ∃ a : Nat, k = Int.ofNat a := by
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := cross_lin A B W N sA tB hP hx
  have e : (A * B) * k = (A * B) * k' := by
    have e1 : (A * B) * k = A * W := by rw [hk]; lib_int
    have e2 : (A * B) * k' = N * B := by rw [hk']; lib_int
    rw [e1, e2, hx]
  have kk : k = k' := CopReduce.int_cancel (ab_ne A B hA0 hB0) e
  refine ⟨k', by rw [hk']; lib_int, ⟨B, by rw [hk, kk]; lib_int⟩, DblRed.sign_q N A k' hNn hAn hA0 hk'⟩

theorem canc_lin (u d n v s t A B sA tB : Int) (c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d)))) (hP : sA * A + tB * B = 1) (hAn : NN A) (hA0 : A ≠ 0)
    (hB0 : B ≠ 0) (hx : A * (2 * v * d) = (u * u + n * n * (d * d * (d * d))) * B)
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) :
    Le intR intCone (u * u + n * n * (d * d * (d * d))) (intR.mul (8 * (n * n * (n * n))) A) :=
  match red_lin A B sA tB _ _ hP hAn hA0 hB0 (DblRed.n_nn u d n) hx with
  | ⟨k, hN, hk, a, hka⟩ => by
    have h1 : IDv k (u * u + n * n * (d * d * (d * d))) := ⟨A, hN⟩
    have h8 := GcdDbl.gcd_dbl u d n v s t k hb hv h1 hk
    rw [hka, hc] at h8
    have le := DescInt.int_dvd_le h8 hc0
    rw [← hka, ← hc] at le
    exact DescInt.canc_le _ k A _ hN hAn le

/-- **Doubling bound, square-root form**: u² ≤ 8n⁴·A. -/
theorem dbl_lin_u (u d n v s t A B sA tB : Int) (c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d)))) (hP : sA * A + tB * B = 1) (hAn : NN A) (hA0 : A ≠ 0)
    (hB0 : B ≠ 0) (hx : A * (2 * v * d) = (u * u + n * n * (d * d * (d * d))) * B)
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) :
    Le intR intCone (u * u) (intR.mul (8 * (n * n * (n * n))) A) :=
  le_trans' intR intCone _ _ _ (DblLow.u_le intR intCone n u (d * d))
    (canc_lin u d n v s t A B sA tB c hb hv hP hAn hA0 hB0 hx hc hc0)

/-- **Doubling bound, square-root form**: d⁴ ≤ 8n⁴·A (1 ≤ n²). -/
theorem dbl_lin_d (u d n v s t A B sA tB : Int) (c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d)))) (hP : sA * A + tB * B = 1) (hAn : NN A) (hA0 : A ≠ 0)
    (hB0 : B ≠ 0) (hx : A * (2 * v * d) = (u * u + n * n * (d * d * (d * d))) * B)
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) (hn : Le intR intCone intR.one (intR.mul n n)) :
    Le intR intCone ((d * d) * (d * d)) (intR.mul (8 * (n * n * (n * n))) A) :=
  le_trans' intR intCone _ _ _ (DblLow.e_le intR intCone n u (d * d) hn)
    (canc_lin u d n v s t A B sA tB c hb hv hP hAn hA0 hB0 hx hc hc0)

end DblRed2

#print axioms DblRed2.cross_lin
#print axioms DblRed2.ab_ne
#print axioms DblRed2.red_lin
#print axioms DblRed2.canc_lin
#print axioms DblRed2.dbl_lin_u
#print axioms DblRed2.dbl_lin_d
