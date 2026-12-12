/-
  ns/AgmonTime.lean — T37 cycle 161: the time sum of ‖u‖²_∞ from Agmon and Cauchy–Schwarz, square-root free.

  Lean 4 core plus ns/SumCS (cs_sum), ns/Riccati (le_add, le_mul_left), NSChain, lib/RingTac. Over the steps
  l of a run, with X_k⁴ ≤ C Z_k P_k (AgmonOpt) and Z_k ≤ M:
      (Σ_k X_k²)² ≤ (Σ_k 1) · C · M · Σ_k P_k
  i.e. ∫‖u‖²_∞ ≤ (T · C · sup Z · ∫‖Δu‖²)^{1/2}: the budget S of SerrinRun is controlled by sup Z and the
  time integral of ‖Δu‖² — the latter is exactly what the energy does not give (R1-gap, discrete form).
-/
import ns.SumCS
import ns.Riccati

namespace AgmonTime
open DetChain NSChain LibRing SumCS

variable {R : Type} (K : CRing R) {I : Type}

theorem lsum_le (P : Cone K) (u v : I → R) (h : ∀ i, Le K P (u i) (v i)) :
    ∀ l : List I, Le K P (lsum K u l) (lsum K v l)
  | [] => le_refl' K P _
  | i :: l => Riccati.le_add K P _ _ _ _ (h i) (lsum_le P u v h l)

theorem lsum_nn (P : Cone K) (u : I → R) (h : ∀ i, P.nn (u i)) : ∀ l : List I, P.nn (lsum K u l)
  | [] => P.nn_zero
  | i :: l => P.nn_add _ _ (h i) (lsum_nn P u h l)

/-- **Time sum of ‖u‖²_∞.** -/
theorem agmon_time (P : Cone K) (X Z Pp : I → R) (C M : R) (hC : P.nn C) (hP : ∀ i, P.nn (Pp i))
    (hA : ∀ i, Le K P (sq K (sq K (X i))) (K.mul C (K.mul (Z i) (Pp i))))
    (hZ : ∀ i, Le K P (Z i) M) (l : List I) :
    Le K P (sq K (lsum K (fun i => sq K (X i)) l))
      (K.mul (lsum K (fun _ => sq K K.one) l) (K.mul (K.mul C M) (lsum K Pp l))) := by
  -- (Σ X²·1)² ≤ (Σ (X²)²)(Σ 1²)
  have cs := cs_sum K P (fun i => sq K (X i)) (fun _ => K.one) l
  rw [lsum_ext K (fun i => K.mul (sq K (X i)) K.one) (fun i => sq K (X i)) (fun i => by lib_ring) l] at cs
  -- Σ (X²)² ≤ Σ C Z P ≤ Σ C M P = C M Σ P
  have s1 := lsum_le K P _ _ hA l
  have s2 := lsum_le K P (fun i => K.mul C (K.mul (Z i) (Pp i))) (fun i => K.mul (K.mul C M) (Pp i)) (fun i => by
    have m := Riccati.le_mul_left K P (K.mul C (Pp i)) _ _ (P.nn_mul _ _ hC (hP i)) (hZ i)
    rw [show K.mul (K.mul C (Pp i)) (Z i) = K.mul C (K.mul (Z i) (Pp i)) by lib_ring,
        show K.mul (K.mul C (Pp i)) M = K.mul (K.mul C M) (Pp i) by lib_ring] at m
    exact m) l
  rw [lsum_mul_left K (K.mul C M) Pp l] at s2
  have s3 := le_trans' K P _ _ _ s1 s2
  have s4 := Riccati.le_mul_left K P (lsum K (fun _ => sq K K.one) l) _ _
    (lsum_nn K P _ (fun _ => P.nn_sq K.one) l) s3
  rw [show K.mul (lsum K (fun _ => sq K K.one) l) (lsum K (fun i => sq K (sq K (X i))) l)
      = K.mul (lsum K (fun i => sq K (sq K (X i))) l) (lsum K (fun _ => sq K K.one) l) by lib_ring] at s4
  exact le_trans' K P _ _ _ cs s4

end AgmonTime

#print axioms AgmonTime.lsum_le
#print axioms AgmonTime.lsum_nn
#print axioms AgmonTime.agmon_time
