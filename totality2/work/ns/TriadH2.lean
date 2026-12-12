/-
  ns/TriadH2.lean — T37 cycle 111: every triad sum of a truncation bounded by H² × L² × L², constant 52.

  Lean 4 core plus ns/DiscreteYoung (young), ns/Sobolev (sobolev), ns/TriadSum, ns/Riccati.
  With a_p = x_p y_p ≥ 0 (x_p² ≤ ω_p = |k_p|^{-4}, y_p² ≤ β_p = |k_p|⁴|û_p|²), Σω ≤ W (= 52 by shell_weight):
      2 (Σ_p a_p Σ_q b_q c(σ_p q))² ≤ 2 · W · (Σβ) · (Σb²) · C
  i.e. |Σ_{p+q+r=0} |û_p| b_q c_r|² ≤ 52 ‖Δu‖² ‖b‖² ‖c‖² for every truncation.
-/
import ns.DiscreteYoung
import ns.Sobolev

namespace TriadH2
open DetChain NSChain LibRing SumCS TriadSum

variable {R : Type} (K : CRing R) {I : Type}

theorem triad_h2 (P : Cone K) (x y ω β b c : I → R) (σ : I → I → I) (l : List I) (W C : R)
    (hxy : ∀ p, P.nn (K.mul (x p) (y p)))
    (hx : ∀ i, Le K P (sq K (x i)) (ω i)) (hy : ∀ i, Le K P (sq K (y i)) (β i)) (hβ : ∀ i, P.nn (β i))
    (hW : Le K P (lsum K ω l) W) (hC : ∀ p, Le K P (lsum K (fun q => sq K (c (σ p q))) l) C) (hCn : P.nn C) :
    Le K P (K.add (sq K (lsum K (fun p => K.mul (K.mul (x p) (y p)) (lsum K (fun q => K.mul (b q) (c (σ p q))) l)) l))
                  (sq K (lsum K (fun p => K.mul (K.mul (x p) (y p)) (lsum K (fun q => K.mul (b q) (c (σ p q))) l)) l)))
      (K.add (K.mul (K.mul W (lsum K β l)) (K.mul (lsum K (fun q => sq K (b q)) l) C))
             (K.mul (K.mul W (lsum K β l)) (K.mul (lsum K (fun q => sq K (b q)) l) C))) := by
  have y1 := DiscreteYoung.young K P (fun p => K.mul (x p) (y p)) b c σ l C hxy hC
  have s := Sobolev.sobolev K P x y ω β l W hx hy hβ hW
  have bn : P.nn (K.mul (lsum K (fun q => sq K (b q)) l) C) :=
    P.nn_mul _ _ (lsum_nn K P _ (fun q => P.nn_sq _) l) hCn
  have m := Riccati.le_mul_left K P _ _ _ bn s
  rw [K.mul_comm (K.mul (lsum K (fun q => sq K (b q)) l) C),
    K.mul_comm (K.mul (lsum K (fun q => sq K (b q)) l) C)] at m
  exact le_trans' K P _ _ _ y1 (Riccati.le_add K P _ _ _ _ m m)

end TriadH2

#print axioms TriadH2.triad_h2
