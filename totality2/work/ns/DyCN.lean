/-
  ns/DyCN.lean — T37 cycle 800 (goal G512 = G509b): for a fixed truncation N the dyadic nonlinearity is controlled
  by the energy, over any ring with a positive cone (ℚ included): with b_0 = 0, b_{N+1} = 0, E = Σ_{n<N} b_{n+1}²,
    Σ_{n<N} (x_n + 2)·dyN(c, b)_n² ≤ C_N·E²,   C_N = Σ_{n<N} (x_n + 2)·(2c_n² + 2c_{n+1}²).
  This is the hypothesis of SemiGlobal, so the semi-implicit dyadic scheme is energy-stable on horizons
  4T·h²·C_N·E_0 ≤ 1.

  Lean 4 core plus ns/DyNBound (dyN_sq), ns/SemiBound (two), ns/DyUnique (sumN_ext_g), ns/RatModel (nn_one'),
  NSChain (mode_le_energy, sumN_mul_left).
    mode_E      b_i² ≤ E for every i (inside by mode_le_energy, outside 0)
    dy_cn       the statement
-/
import ns.DyNBound
import ns.SemiBound
import ns.DyUnique

namespace DyCN
open DetChain NSChain LibRing DyadicLarge DyNBound

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem mode_E (b : Nat → R) (N : Nat) (h0 : b 0 = K.zero) (hN : ∀ i, N + 1 ≤ i → b i = K.zero) :
    ∀ i, Le K P (K.mul (b i) (b i)) (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N) := by
  have hE : P.nn (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N) := sq_sum_nonneg K P (fun n => b (n + 1)) N
  have z : ∀ i, b i = K.zero → Le K P (K.mul (b i) (b i)) (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N) := by
    intro i hi; rw [hi, mul_zero K]; exact ⟨_, hE, K.zero_add _⟩
  intro i
  cases i with
  | zero => exact z 0 h0
  | succ j =>
    cases Nat.lt_or_ge j N with
    | inl l => exact mode_le_energy K P (fun n => b (n + 1)) N j l
    | inr g => exact z (j + 1) (hN (j + 1) (Nat.succ_le_succ g))

theorem dy_cn (b c x : Nat → R) (N : Nat) (hx : ∀ n, P.nn (x n)) (h0 : b 0 = K.zero)
    (hN : ∀ i, N + 1 ≤ i → b i = K.zero) :
    Le K P (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (dyN K c b n) (dyN K c b n))) N)
      (K.mul (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one))
          (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) N)
        (K.mul (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N) (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N))) := by
  generalize hEd : sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N = E
  have mE := mode_E K P b N h0 hN
  rw [hEd] at mE
  have hEn : P.nn E := by rw [← hEd]; exact sq_sum_nonneg K P (fun n => b (n + 1)) N
  have pt : ∀ n, Le K P (K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (dyN K c b n) (dyN K c b n)))
      (K.mul (K.mul (K.add (x n) (K.add K.one K.one))
          (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) (K.mul E E)) := by
    intro n
    have d := dyN_sq K P c b n E E E hEn (mE n) (mE (n + 1)) (mE (n + 2)) hEn
    have d' := le_mul_nn K P (K.add (x n) (K.add K.one K.one)) _ _
      (P.nn_add _ _ (hx n) (P.nn_add _ _ (RatModel.nn_one' K P) (RatModel.nn_one' K P))) d
    apply le_trans' K P _ _ _ d'
    refine ⟨K.zero, P.nn_zero, ?_⟩
    unfold MidRecover.two SemiBound.two; lib_ring
  have sm := sum_le K P _ _ pt N
  have e : sumN K (fun n => K.mul (K.mul (K.add (x n) (K.add K.one K.one))
        (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) (K.mul E E)) N
      = K.mul (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one))
        (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) N) (K.mul E E) := by
    rw [K.mul_comm (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one))
        (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) N) (K.mul E E),
      ← sumN_mul_left]
    apply DyUnique.sumN_ext_g
    intro n _; lib_ring
  rw [e] at sm; exact sm

end Gen

end DyCN

#print axioms DyCN.mode_E
#print axioms DyCN.dy_cn
