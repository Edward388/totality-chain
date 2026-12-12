/-
  bsd/DblRed.lean — T39 goal G906a4-3d2c: the doubling height bound against the reduced coordinates of 2R.
  R = (u/d², v/d³) (s·u + t·d = 1, v² = u(u² − n²d⁴)); the point 2R written in lowest terms as U/D²
  (sP·U + tP·D = 1, U ≥ 0, U, D ≠ 0) with x(2R) = N/(2vd)², N = u² + n²d⁴, i.e. U·(2vd)² = N·D². Then the
  cancelled factor g with N = g·U divides (2vd)² (bsd/TorIntN.cross_div + cancellation), g ≥ 0, and
  (bsd/DblBound)
      u² ≤ 8n⁴·U,    d⁴ ≤ 8n⁴·U  (1 ≤ n²).
    sign_q, prod_ne, red_g, dbl_red_u, dbl_red_d
  Lean 4 core plus bsd/DblBound, bsd/TorIntN, bsd/CopReduce.
-/
import bsd.DblBound
import bsd.TorIntN
import bsd.CopReduce

namespace DblRed
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem sign_q (N U k : Int) (hN : NN N) (hU : NN U) (hU0 : U ≠ 0) (h : N = U * k) : ∃ a : Nat, k = Int.ofNat a := by
  obtain ⟨n0, h0⟩ := hN
  obtain ⟨m, hm⟩ := hU
  cases m with
  | zero => exact absurd hm hU0
  | succ m =>
    cases k with
    | ofNat a => exact ⟨a, rfl⟩
    | negSucc j =>
      rw [h0, hm] at h
      exact Int.noConfusion h

theorem prod_ne (U D : Int) (hU0 : U ≠ 0) (hD0 : D ≠ 0) : U * (D * D) ≠ 0 := fun e =>
  match int_noZD U (D * D) e with
  | Or.inl h => hU0 h
  | Or.inr h =>
    match int_noZD D D h with
    | Or.inl h' => hD0 h'
    | Or.inr h' => hD0 h'

/-- The cancelled factor: N = g·U, g ∣ (2vd)², g ≥ 0. -/
theorem red_g (U D sP tP W N : Int) (hP : sP * U + tP * D = 1) (hUn : NN U) (hU0 : U ≠ 0) (hD0 : D ≠ 0)
    (hNn : NN N) (hx : U * W = N * (D * D)) :
    ∃ g : Int, N = g * U ∧ IDv g W ∧ ∃ a : Nat, g = Int.ofNat a := by
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := TorIntN.cross_div U D W N sP tP hP hx
  have e : (U * (D * D)) * k = (U * (D * D)) * k' := by
    have e1 : (U * (D * D)) * k = U * W := by rw [hk]; lib_int
    have e2 : (U * (D * D)) * k' = N * (D * D) := by rw [hk']; lib_int
    rw [e1, e2, hx]
  have kk : k = k' := CopReduce.int_cancel (prod_ne U D hU0 hD0) e
  refine ⟨k', by rw [hk']; lib_int, ⟨D * D, by rw [hk, kk]; lib_int⟩, sign_q N U k' hNn hUn hU0 hk'⟩

theorem n_nn (u d n : Int) : NN (u * u + n * n * (d * d * (d * d))) :=
  intCone.nn_add _ _ (nn_sq' u) (intCone.nn_mul _ _ (nn_sq' n) (nn_sq' (d * d)))

/-- **Doubling bound, reduced form**: u² ≤ 8n⁴·U. -/
theorem dbl_red_u (u d n v s t U D sP tP : Int) (c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d)))) (hP : sP * U + tP * D = 1) (hUn : NN U) (hU0 : U ≠ 0)
    (hD0 : D ≠ 0) (hx : U * ((2 * v * d) * (2 * v * d)) = (u * u + n * n * (d * d * (d * d))) * (D * D))
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) :
    Le intR intCone (u * u) (intR.mul (8 * (n * n * (n * n))) U) :=
  match red_g U D sP tP _ _ hP hUn hU0 hD0 (n_nn u d n) hx with
  | ⟨g, hN, hD, a, hg⟩ => DblBound.dbl_u u d n v s t g U a c hb hv hN hD hUn hg hc hc0

/-- **Doubling bound, reduced form**: d⁴ ≤ 8n⁴·U (1 ≤ n²). -/
theorem dbl_red_d (u d n v s t U D sP tP : Int) (c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d)))) (hP : sP * U + tP * D = 1) (hUn : NN U) (hU0 : U ≠ 0)
    (hD0 : D ≠ 0) (hx : U * ((2 * v * d) * (2 * v * d)) = (u * u + n * n * (d * d * (d * d))) * (D * D))
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) (hn : Le intR intCone intR.one (intR.mul n n)) :
    Le intR intCone ((d * d) * (d * d)) (intR.mul (8 * (n * n * (n * n))) U) :=
  match red_g U D sP tP _ _ hP hUn hU0 hD0 (n_nn u d n) hx with
  | ⟨g, hN, hD, a, hg⟩ => DblBound.dbl_d u d n v s t g U a c hb hv hN hD hUn hg hc hc0 hn

end DblRed

#print axioms DblRed.sign_q
#print axioms DblRed.prod_ne
#print axioms DblRed.red_g
#print axioms DblRed.n_nn
#print axioms DblRed.dbl_red_u
#print axioms DblRed.dbl_red_d
