/-
  ns/DissBudgetS.lean — T37 cycle 188: the dissipation budget of a discrete run.

  Lean 4 core plus ns/SerrinRun (aRun), ns/SerrinAgmon (sumA_succ), lib/OField, lib/RingTac. If every step obeys
      Z_{k+1} ≤ Z_k + h (c X_k r_k s_k − ν s_k²),   r_k² = Z_k,
  then with a_k = h c² X_k² / (2ν) (aRun):
      2 Z_{k+1} + h ν s_k² ≤ 2 Z_k + 2 a_k Z_k                                            (diss_step)
      2 Z_N + h ν Σ_{k<N} s_k² ≤ 2 Z_0 + 2 Σ_{k<N} a_k Z_k                                 (diss_budget)
  ∫‖Δu‖² — the quantity SerrinAgmon needs and the energy does not give — is bounded by Z_0 and ∫‖u‖²_∞ Z.
-/
import ns.SerrinAgmon

namespace DissBudgetS
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum SerrinRun SerrinAgmon

variable {R : Type} (K : CRing R) (P : Pos K)

theorem diss_step (F : OF K P) (Z Z' r s X h c ν : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hr : K.mul r r = Z)
    (step : le K P Z' (K.add Z (K.mul h (sub K (K.mul (K.mul (K.mul c X) r) s) (K.mul ν (K.mul s s))))))
    : le K P (K.add (K.add Z' Z') (K.mul (K.mul h ν) (K.mul s s)))
        (K.add (K.add Z Z) (K.add (K.mul (K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z)
          (K.mul (K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z))) := by
  have hi := F.mul_inv _ hν0
  have hinv := nn_inv K P F _ (P.nn_add _ _ hν hν) hν0
  -- the remainder is h · 2i · (cXr − νs)² with i = (2ν)⁻¹
  have sq : P.nn (K.mul h (K.mul (K.add (F.inv (K.add ν ν)) (F.inv (K.add ν ν)))
      (K.mul (sub K (K.mul (K.mul c X) r) (K.mul ν s)) (sub K (K.mul (K.mul c X) r) (K.mul ν s))))) :=
    P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_add _ _ hinv hinv) (P.nn_sq _))
  unfold le at step ⊢
  have e : sub K (K.add (K.add Z Z) (K.add (K.mul (K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z)
          (K.mul (K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z)))
        (K.add (K.add Z' Z') (K.mul (K.mul h ν) (K.mul s s)))
      = K.add (K.add (sub K (K.add Z (K.mul h (sub K (K.mul (K.mul (K.mul c X) r) s) (K.mul ν (K.mul s s))))) Z')
          (sub K (K.add Z (K.mul h (sub K (K.mul (K.mul (K.mul c X) r) s) (K.mul ν (K.mul s s))))) Z'))
          (K.mul h (K.mul (K.add (F.inv (K.add ν ν)) (F.inv (K.add ν ν)))
            (K.mul (sub K (K.mul (K.mul c X) r) (K.mul ν s)) (sub K (K.mul (K.mul c X) r) (K.mul ν s))))) := by
    rw [← hr]
    have e3 : K.mul h (K.mul (K.add (F.inv (K.add ν ν)) (F.inv (K.add ν ν)))
          (K.mul (sub K (K.mul (K.mul c X) r) (K.mul ν s)) (sub K (K.mul (K.mul c X) r) (K.mul ν s))))
        = K.add (K.mul h (K.mul (K.add (F.inv (K.add ν ν)) (F.inv (K.add ν ν))) (K.mul (K.mul (K.mul c c) (K.mul X X)) (K.mul r r))))
            (K.add (K.neg (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) (K.mul h (K.add (K.mul (K.mul (K.mul c X) r) s) (K.mul (K.mul (K.mul c X) r) s)))))
              (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) (K.mul h (K.mul ν (K.mul s s))))) := by lib_ring
    rw [e3, hi]; lib_ring
  rw [e]
  exact P.nn_add _ _ (P.nn_add _ _ step step) sq

/-- **Dissipation budget of a run.** -/
theorem diss_budget (F : OF K P) (Z r s X : Nat → R) (h c ν : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k))))))) :
    ∀ N, le K P (K.add (K.add (Z N) (Z N)) (K.mul (K.mul h ν) (sumA K (fun k => K.mul (s k) (s k)) N)))
      (K.add (K.add (Z 0) (Z 0))
        (K.add (sumA K (fun k => K.mul (aRun K P F h c ν X k) (Z k)) N)
          (sumA K (fun k => K.mul (aRun K P F h c ν X k) (Z k)) N)))
  | 0 => by
    show le K P (K.add (K.add (Z 0) (Z 0)) (K.mul (K.mul h ν) K.zero)) (K.add (K.add (Z 0) (Z 0)) (K.add K.zero K.zero))
    unfold le; rw [show sub K (K.add (K.add (Z 0) (Z 0)) (K.add K.zero K.zero))
      (K.add (K.add (Z 0) (Z 0)) (K.mul (K.mul h ν) K.zero)) = K.zero by lib_ring]; exact P.nn_zero
  | N + 1 => by
    have ih := diss_budget F Z r s X h c ν hh hν hν0 hr step N
    have st := diss_step K P F (Z N) (Z (N + 1)) (r N) (s N) (X N) h c ν hh hν hν0 (hr N) (step N)
    rw [sumA_succ, sumA_succ]
    unfold le at ih st ⊢
    have e : sub K (K.add (K.add (Z 0) (Z 0))
          (K.add (K.add (sumA K (fun k => K.mul (aRun K P F h c ν X k) (Z k)) N) (K.mul (aRun K P F h c ν X N) (Z N)))
            (K.add (sumA K (fun k => K.mul (aRun K P F h c ν X k) (Z k)) N) (K.mul (aRun K P F h c ν X N) (Z N)))))
        (K.add (K.add (Z (N + 1)) (Z (N + 1)))
          (K.mul (K.mul h ν) (K.add (sumA K (fun k => K.mul (s k) (s k)) N) (K.mul (s N) (s N)))))
      = K.add (sub K (K.add (K.add (Z 0) (Z 0))
            (K.add (sumA K (fun k => K.mul (aRun K P F h c ν X k) (Z k)) N)
              (sumA K (fun k => K.mul (aRun K P F h c ν X k) (Z k)) N)))
            (K.add (K.add (Z N) (Z N)) (K.mul (K.mul h ν) (sumA K (fun k => K.mul (s k) (s k)) N))))
          (sub K (K.add (K.add (Z N) (Z N))
              (K.add (K.mul (K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul (X N) (X N))))) (Z N))
                (K.mul (K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul (X N) (X N))))) (Z N))))
            (K.add (K.add (Z (N + 1)) (Z (N + 1))) (K.mul (K.mul h ν) (K.mul (s N) (s N))))) := by
      show _ = K.add _ (sub K (K.add (K.add (Z N) (Z N)) (K.add (K.mul (aRun K P F h c ν X N) (Z N))
        (K.mul (aRun K P F h c ν X N) (Z N)))) _)
      lib_ring
    rw [e]; exact P.nn_add _ _ ih st

end DissBudgetS

#print axioms DissBudgetS.diss_step
#print axioms DissBudgetS.diss_budget
