/-
  ns/Sobolev.lean — T37 cycle 97: the discrete Sobolev embedding H² ⊂ L^∞ (Fourier side) in 3D, with a
  constant independent of the truncation.

  Lean 4 core plus ns/Basel (cN, lattice), ns/WeightedCS (weighted_cs), ns/TriadSum (lsum_le, lsum_nn).
  Modes are grouped in cube shells: shell n (|k|∞ = n + 1) is a list of at most 26(n+1)² modes, each with
  weight ω_i = |k_i|^{-4} ≤ u_n⁴ (u_n = 1/(n+1)). Then
      Σ_{n≤N} Σ_{i∈shell n} ω_i ≤ 52                                       shell_weight
      (Σ_i x_i y_i)² ≤ W · Σ_i β_i   when x_i² ≤ ω_i, y_i² ≤ β_i, Σω ≤ W            sobolev
  (with |a_i| = |k_i|^{-2}·|k_i|²|a_i|, β = |k|⁴a² and W = 52 from shell_weight)
  i.e. ‖u‖_∞ ≤ Σ|û_k| ≤ √52 ‖Δu‖ for every truncation (the shell count is LatticeSum.shell_count).
-/
import ns.Basel
import ns.WeightedCS

namespace Sobolev
open DetChain NSChain LibRing Basel TriadSum

variable {R : Type} (K : CRing R) {I : Type}

theorem cN_add (a : Nat) : ∀ b, cN K (a + b) = K.add (cN K a) (cN K b)
  | 0 => by show cN K a = K.add (cN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add (cN K (a + b)) K.one = K.add (cN K a) (K.add (cN K b) K.one)
    rw [cN_add a b]; lib_ring

theorem cN_mul (a : Nat) : ∀ b, cN K (a * b) = K.mul (cN K a) (cN K b)
  | 0 => by show K.zero = K.mul (cN K a) K.zero; lib_ring
  | b + 1 => by
    show cN K (a * b + a) = K.mul (cN K a) (K.add (cN K b) K.one)
    rw [cN_add, cN_mul a b]; lib_ring

theorem cN_le (P : Cone K) (a b : Nat) (h : a ≤ b) : Le K P (cN K a) (cN K b) := by
  have ⟨c, hc⟩ := Nat.le.dest h
  exact ⟨cN K c, cN_nn K P (Basel.one_nn K P) c, by rw [← hc, cN_add]⟩

/-- Σ over a list ≤ length · bound. -/
theorem lsum_le_len (P : Cone K) (f : I → R) (b : R) (hb : P.nn b) :
    ∀ l : List I, (∀ i, List.Mem i l → Le K P (f i) b) → Le K P (lsum K f l) (K.mul (cN K l.length) b)
  | [], _ => ⟨K.zero, P.nn_zero, by show K.add K.zero K.zero = K.mul K.zero b; lib_ring⟩
  | i :: l, h => by
    have ih := lsum_le_len P f b hb l (fun j hj => h j (List.Mem.tail i hj))
    have hi := h i (List.Mem.head l)
    have s := Riccati.le_add K P _ _ _ _ hi ih
    refine le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩
    show K.add (K.add b (K.mul (cN K l.length) b)) K.zero = K.mul (K.add (cN K l.length) K.one) b
    lib_ring

/-- **Shell weight**: Σ_{n≤N} Σ_{i∈shell n} ω_i ≤ 52. -/
theorem shell_weight (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (ω : I → R) (N : Nat)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K P (ω i) (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n)))) :
    Le K P (sumN K (fun n => lsum K ω (shell n)) (N + 1)) (K.mul (cN K 26) (K.add K.one K.one)) := by
  have u4 : ∀ n, P.nn (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n))) := fun n => P.nn_mul _ _ (P.nn_sq _) (P.nn_sq _)
  have step : ∀ n, Le K P (lsum K ω (shell n))
      (K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n))))) := by
    intro n
    refine le_trans' K P _ _ _ (lsum_le_len K P ω _ (u4 n) (shell n) (hw n)) ?_
    have c := cN_le K P _ _ (hlen n)
    rw [cN_mul, cN_mul] at c
    have := Riccati.le_mul_left K P _ _ _ (u4 n) c
    refine le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, by lib_ring⟩ (le_trans' K P _ _ _ this ⟨K.zero, P.nn_zero, by lib_ring⟩)
  have tot : ∀ M, Le K P (sumN K (fun n => lsum K ω (shell n)) M)
      (sumN K (fun n => K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1)))
        (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n))))) M) := by
    intro M
    induction M with
    | zero => exact le_refl' K P _
    | succ M ih => exact Riccati.le_add K P _ _ _ _ ih (step M)
  exact le_trans' K P _ _ _ (tot (N + 1)) (lattice K P u hu N)

/-- **Sobolev, Fourier side**: (Σ x_i y_i)² ≤ W·Σβ when x_i² ≤ ω_i, y_i² ≤ β_i and Σω ≤ W. -/
theorem sobolev (P : Cone K) (x y ω β : I → R) (l : List I) (W : R)
    (hx : ∀ i, Le K P (SumCS.sq K (x i)) (ω i)) (hy : ∀ i, Le K P (SumCS.sq K (y i)) (β i))
    (hβ : ∀ i, P.nn (β i)) (hW : Le K P (lsum K ω l) W) :
    Le K P (SumCS.sq K (lsum K (fun i => K.mul (x i) (y i)) l)) (K.mul W (lsum K β l)) := by
  have w := WeightedCS.weighted_cs K P x y ω β l hx hy hβ
  have m := Riccati.le_mul_left K P _ _ _ (lsum_nn K P β hβ l) hW
  rw [K.mul_comm (lsum K β l), K.mul_comm (lsum K β l)] at m
  exact le_trans' K P _ _ _ w m

end Sobolev

#print axioms Sobolev.cN_add
#print axioms Sobolev.cN_mul
#print axioms Sobolev.cN_le
#print axioms Sobolev.lsum_le_len
#print axioms Sobolev.shell_weight
#print axioms Sobolev.sobolev
