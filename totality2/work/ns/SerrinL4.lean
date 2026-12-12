/-
  ns/SerrinL4.lean — T37 goal G795-T3: the discrete critical-norm continuation criterion in L⁴_t H¹ form, over an
  ordered field. Enstrophy step of SerrinRun, Z_{k+1} ≤ Z_k + h(T_k − ν s_k²) (T_k the transfer term, s_k² = ‖Δu_k‖²),
  with the Agmon-type bound T_k⁴ ≤ m·Z_k³·s_k⁶ (T ≤ cXrs, X⁴ ≤ C·Z·s², r² = Z), and q·iq = 1 for q = 4ν³:
    young_step  Z_{k+1} ≤ (1 + h·m·iq·Z_k²)·Z_k            (RootYoung.root4 with a = νs², D = m·iq·Z³)
    l4_cont     Z_n·(1 − Σ_{k<n} h·m·iq·Z_k²) ≤ Z_0        (GoodGron.rec_var, GoodSum.prod_sum)
  So the enstrophy stays below Z_0/(1 − S) while (m/(4ν³))·Σ hZ_k² ≤ S < 1: the critical norm ∫‖∇u‖⁴ controls the
  enstrophy, with constants independent of the truncation.
  Lean 4 core plus ns/GoodSum, ns/RootYoung.
-/
import ns.GoodSum
import ns.RootYoung

namespace SerrinL4
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodGron GoodSum RootYoung

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem young_step (ν m iq h Z0 Z1 s T : R) (hν : O.nn ν) (hm : O.nn m) (hiq : O.nn iq) (hh : O.nn h)
    (hZ : O.nn Z0)
    (hq : K.mul (K.mul (four K) (K.mul (K.mul ν ν) ν)) iq = K.one)
    (hT : Le K O.toCone (K.mul (K.mul T T) (K.mul T T))
      (K.mul m (K.mul (K.mul (K.mul Z0 Z0) Z0) (K.mul (K.mul (K.mul s s) (K.mul s s)) (K.mul s s)))))
    (step : Le K O.toCone Z1 (K.add Z0 (K.mul h (K.add T (K.neg (K.mul ν (K.mul s s))))))) :
    Le K O.toCone Z1 (K.mul (K.add K.one (K.mul (K.mul h (K.mul m iq)) (K.mul Z0 Z0))) Z0) := by
  have ha : O.nn (K.mul ν (K.mul s s)) := O.nn_mul _ _ hν (O.nn_sq s)
  have hD : O.nn (K.mul (K.mul m iq) (K.mul (K.mul Z0 Z0) Z0)) :=
    O.nn_mul _ _ (O.nn_mul _ _ hm hiq) (O.nn_mul _ _ (O.nn_sq Z0) hZ)
  have e : K.mul (four K) (K.mul (K.mul (K.mul (K.mul ν (K.mul s s)) (K.mul ν (K.mul s s))) (K.mul ν (K.mul s s)))
        (K.mul (K.mul m iq) (K.mul (K.mul Z0 Z0) Z0)))
      = K.mul (K.mul (K.mul (four K) (K.mul (K.mul ν ν) ν)) iq)
          (K.mul m (K.mul (K.mul (K.mul Z0 Z0) Z0) (K.mul (K.mul (K.mul s s) (K.mul s s)) (K.mul s s)))) := by
    generalize four K = f
    lib_ring
  have h4 : Le K O.toCone (K.mul (K.mul T T) (K.mul T T))
      (K.mul (four K) (K.mul (K.mul (K.mul (K.mul ν (K.mul s s)) (K.mul ν (K.mul s s))) (K.mul ν (K.mul s s)))
        (K.mul (K.mul m iq) (K.mul (K.mul Z0 Z0) Z0)))) := by
    rw [e, hq]
    refine le_trans' K O.toCone _ _ _ hT ⟨K.zero, O.nn_zero, ?_⟩
    generalize K.mul m (K.mul (K.mul (K.mul Z0 Z0) Z0) (K.mul (K.mul (K.mul s s) (K.mul s s)) (K.mul s s))) = W
    lib_ring
  have r := root4 K O _ _ T ha hD h4
  have r' := le_mul_nn K O.toCone h _ _ hh
    (le_add' K O.toCone _ _ _ _ r (le_refl' K O.toCone (K.neg (K.mul ν (K.mul s s)))))
  refine le_trans' K O.toCone _ _ _ step (le_trans' K O.toCone _ _ _
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone Z0) r') ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

/-- **Discrete L⁴_t H¹ continuation.** -/
theorem l4_cont (ν m iq h : R) (Z s T : Nat → R) (hν : O.nn ν) (hm : O.nn m) (hiq : O.nn iq) (hh : O.nn h)
    (hZ : ∀ k, O.nn (Z k))
    (hq : K.mul (K.mul (four K) (K.mul (K.mul ν ν) ν)) iq = K.one)
    (hT : ∀ k, Le K O.toCone (K.mul (K.mul (T k) (T k)) (K.mul (T k) (T k)))
      (K.mul m (K.mul (K.mul (K.mul (Z k) (Z k)) (Z k)) (K.mul (K.mul (K.mul (s k) (s k)) (K.mul (s k) (s k))) (K.mul (s k) (s k))))))
    (step : ∀ k, Le K O.toCone (Z (k + 1)) (K.add (Z k) (K.mul h (K.add (T k) (K.neg (K.mul ν (K.mul (s k) (s k))))))))
    (n : Nat) (h1 : O.nn (K.add K.one (K.neg (xs K (fun k => K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k))) n)))) :
    Le K O.toCone (K.mul (Z n) (K.add K.one (K.neg (xs K (fun k => K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k))) n))))
      (Z 0) := by
  have hx : ∀ k, O.nn (K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k))) := fun k =>
    O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hm hiq)) (O.nn_sq _)
  have st : ∀ k, Le K O.toCone (Z (k + 1))
      (K.add (K.mul (g1 K (fun k => K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k))) k) (Z k)) K.zero) := by
    intro k
    refine le_trans' K O.toCone _ _ _
      (young_step K O ν m iq h (Z k) (Z (k + 1)) (s k) (T k) hν hm hiq hh (hZ k) hq (hT k) (step k))
      ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.mul (K.add K.one (K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k)))) (Z k)) K.zero
      = K.add (K.mul (K.add K.one (K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k)))) (Z k)) K.zero
    rfl
  have g := rec_var K O _ K.zero Z (one_le_g1 K O _ hx) O.nn_zero st n
  have a := ForceSob.le_mul_right' K O.toCone g h1
  have hC : O.nn (K.add (Z 0) (K.mul (castN K n) K.zero)) := O.nn_add _ _ (hZ 0) (O.nn_mul _ _ (cast_nn K O n) O.nn_zero)
  have b := le_mul_nn K O.toCone _ _ _ hC (prod_sum K O _ hx n)
  refine le_trans' K O.toCone _ _ _ a (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ b ⟨K.zero, O.nn_zero, ?_⟩))
  · generalize gprod K (g1 K (fun k => K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k)))) n = P
    generalize xs K (fun k => K.mul (K.mul h (K.mul m iq)) (K.mul (Z k) (Z k))) n = S
    generalize castN K n = c
    generalize Z 0 = z
    lib_ring
  · generalize castN K n = c
    generalize Z 0 = z
    lib_ring

end Gen
end SerrinL4

#print axioms SerrinL4.young_step
#print axioms SerrinL4.l4_cont
