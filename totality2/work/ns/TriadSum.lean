/-
  ns/TriadSum.lean — T37 cycle 56: the whole 3D transfer of a truncation, bounded with an explicit
  truncation-dependent constant.

  Lean 4 core plus ns/TriadBound, ns/SumCS, ns/Riccati (le_add). For triads t ∈ l with terms
  T_t = (u_t·k_t)(v_t·w_t):
      (Σ_t T_t)² ≤ |l| · Σ_t |u_t|²|k_t|²|v_t|²|w_t|²
  (|l| = number of triads, as Σ 1). The factor |l| grows with the truncation: this is the exact place
  where a uniform bound (R1) must improve on Cauchy–Schwarz (by the dyadic/Littlewood–Paley counting
  of interacting triads).
    lsum_le      termwise ≤ ⇒ sums ≤
    transfer_sq  the bound above
-/
import ns.TriadBound
import ns.SumCS
import ns.Riccati

namespace TriadSum
open DetChain NSChain CFKernel TriadBound SumCS

variable {R : Type} (K : CRing R) {I : Type}

theorem lsum_le (P : Cone K) (f g : I → R) (h : ∀ i, Le K P (f i) (g i)) :
    ∀ l : List I, Le K P (lsum K f l) (lsum K g l)
  | [] => le_refl' K P _
  | i :: l => Riccati.le_add K P _ _ _ _ (h i) (lsum_le P f g h l)

theorem lsum_nn (P : Cone K) (f : I → R) (h : ∀ i, P.nn (f i)) : ∀ l : List I, P.nn (lsum K f l)
  | [] => P.nn_zero
  | i :: l => P.nn_add _ _ (h i) (lsum_nn P f h l)

theorem one_nn (P : Cone K) : P.nn K.one := by
  have e := P.nn_sq K.one
  rw [K.one_mul] at e
  exact e

/-- **Transfer bound**: (Σ T)² ≤ |l| Σ |u|²|k|²|v|²|w|². -/
theorem transfer_sq (P : Cone K) (u k v w : I → V R) (l : List I) :
    Le K P (sq K (lsum K (fun t => K.mul (dot K (u t) (k t)) (dot K (v t) (w t))) l))
      (K.mul (lsum K (fun t => K.mul (K.mul (dot K (u t) (u t)) (dot K (k t) (k t)))
          (K.mul (dot K (v t) (v t)) (dot K (w t) (w t)))) l) (lsum K (fun _ => K.one) l)) := by
  have one1 : ∀ t : I, sq K ((fun _ : I => K.one) t) = K.one := fun _ => K.one_mul _
  have e1 : lsum K (fun t => K.mul (dot K (u t) (k t)) (dot K (v t) (w t))) l
      = lsum K (fun t => K.mul (K.mul (dot K (u t) (k t)) (dot K (v t) (w t))) ((fun _ : I => K.one) t)) l :=
    lsum_ext K _ _ (fun t => by
      show _ = K.mul _ K.one
      rw [K.mul_comm (K.mul _ _) K.one, K.one_mul]) l
  have cs := cs_sum K P (fun t => K.mul (dot K (u t) (k t)) (dot K (v t) (w t))) (fun _ => K.one) l
  rw [← e1, lsum_ext K _ _ one1 l] at cs
  refine le_trans' K P _ _ _ cs ?_
  rw [K.mul_comm _ (lsum K (fun _ => K.one) l), K.mul_comm _ (lsum K (fun _ => K.one) l)]
  apply Riccati.le_mul_left K P _ _ _ (lsum_nn K P _ (fun _ => one_nn K P) l)
  apply lsum_le K P
  intro t
  have b := triad_sq_bound K P (u t) (k t) (v t) (w t)
  have e : sq K (K.mul (dot K (u t) (k t)) (dot K (v t) (w t)))
      = K.mul (K.mul (dot K (u t) (k t)) (dot K (u t) (k t))) (K.mul (dot K (v t) (w t)) (dot K (v t) (w t))) := by
    unfold SumCS.sq
    generalize dot K (u t) (k t) = A
    generalize dot K (v t) (w t) = B
    rw [K.mul_assoc, ← K.mul_assoc B A B, K.mul_comm B A, K.mul_assoc A B B, ← K.mul_assoc]
  rw [e]; exact b

end TriadSum

#print axioms TriadSum.lsum_le
#print axioms TriadSum.lsum_nn
#print axioms TriadSum.one_nn
#print axioms TriadSum.transfer_sq
