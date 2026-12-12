/-
  ns/TriadLinf.lean — T37 cycle 203: the stretching bound in L^∞ × H¹ × H² form for any truncation.

  Lean 4 core plus ns/TriadSum (lsum_le, lsum_nn), ns/SumCS (cs_sum, sq), NSChain (lsum, lsum_mul_left), lib/RingTac.
    wdev_eq      Σ_j a_j (S_j − y)² = Q − 2yM + y²A        (A = Σa, M = ΣaS, Q = ΣaS²)
    wcs          a ≥ 0 ⇒ (Σ a S)² ≤ (Σ a)(Σ a S²)          (weighted Cauchy–Schwarz without square roots)
    triad_linf   a ≥ 0, (Σ_q b_q c_{σ(p,q)})² ≤ B for each p ⇒ (Σ_p a_p Σ_q b_q c_{σ(p,q)})² ≤ (Σ a)² B
    stretch      with cs_sum for the inner sum and Σ_q c_{σ(p,q)}² ≤ C:
                 (Σ_p a_p Σ_q b_q c_{σ(p,q)})² ≤ (Σ a)² (Σ b²) C
  With a_p = |û_p| (Σa = Wiener norm ≥ ‖u‖_∞), b_q = |k_q||û_q| (Σb² = Z), c_r = |k_r|²|û_r| (C = P, σ(p,·)
  injective): |stretching| ≤ X·√Z·√P — the bound c X r s of YoungStep / LocalCont with c = 1 (times the vector
  factors of TriadBound), for every truncation, no |l| factor.
-/
import ns.TriadSum

namespace TriadLinf
open DetChain NSChain LibRing SumCS TriadSum

variable {R : Type} (K : CRing R) {I : Type}

theorem wdev_eq (a S : I → R) (y : R) : ∀ l : List I,
    lsum K (fun j => K.mul (a j) (sq K (sub K (S j) y))) l
      = K.add (sub K (lsum K (fun j => K.mul (a j) (sq K (S j))) l)
          (K.mul (K.add y y) (lsum K (fun j => K.mul (a j) (S j)) l)))
          (K.mul (K.mul y y) (lsum K a l))
  | [] => by show K.zero = K.add (sub K K.zero (K.mul (K.add y y) K.zero)) (K.mul (K.mul y y) K.zero); lib_ring
  | j :: l => by
    show K.add (K.mul (a j) (sq K (sub K (S j) y))) (lsum K (fun j => K.mul (a j) (sq K (sub K (S j) y))) l)
      = K.add (sub K (K.add (K.mul (a j) (sq K (S j))) (lsum K (fun j => K.mul (a j) (sq K (S j))) l))
          (K.mul (K.add y y) (K.add (K.mul (a j) (S j)) (lsum K (fun j => K.mul (a j) (S j)) l))))
          (K.mul (K.mul y y) (K.add (a j) (lsum K a l)))
    rw [wdev_eq a S y l]; unfold sq; lib_ring

/-- **Weighted Cauchy–Schwarz.** -/
theorem wcs (P : Cone K) (a S : I → R) (ha : ∀ i, P.nn (a i)) : ∀ l : List I,
    Le K P (sq K (lsum K (fun i => K.mul (a i) (S i)) l))
      (K.mul (lsum K a l) (lsum K (fun i => K.mul (a i) (sq K (S i))) l))
  | [] => ⟨K.zero, P.nn_zero, by show K.add (sq K K.zero) K.zero = K.mul K.zero K.zero; unfold sq; lib_ring⟩
  | j :: l => by
    cases wcs P a S ha l with
    | intro d hd =>
      -- new gap = old gap + a_j · Σ_i a_i (S_i − S_j)²
      have dev := wdev_eq K a S (S j) l
      refine ⟨K.add d (K.mul (a j) (lsum K (fun i => K.mul (a i) (sq K (sub K (S i) (S j)))) l)),
        P.nn_add _ _ hd.1 (P.nn_mul _ _ (ha j) (lsum_nn K P _ (fun i => P.nn_mul _ _ (ha i) (P.nn_sq _)) l)), ?_⟩
      rw [dev]
      show K.add (sq K (K.add (K.mul (a j) (S j)) (lsum K (fun i => K.mul (a i) (S i)) l))) _
        = K.mul (K.add (a j) (lsum K a l)) (K.add (K.mul (a j) (sq K (S j))) (lsum K (fun i => K.mul (a i) (sq K (S i))) l))
      have ed : d = sub K (K.mul (lsum K a l) (lsum K (fun i => K.mul (a i) (sq K (S i))) l))
          (sq K (lsum K (fun i => K.mul (a i) (S i)) l)) := by
        rw [← hd.2]; lib_ring
      rw [ed]
      unfold sq; lib_ring

/-- **Triad sum with an L^∞ factor.** -/
theorem triad_linf (P : Cone K) (a S : I → R) (B : R) (l : List I) (ha : ∀ i, P.nn (a i))
    (hS : ∀ i, Le K P (sq K (S i)) B) :
    Le K P (sq K (lsum K (fun i => K.mul (a i) (S i)) l)) (K.mul (sq K (lsum K a l)) B) := by
  have w := wcs K P a S ha l
  have s := lsum_le K P (fun i => K.mul (a i) (sq K (S i))) (fun i => K.mul B (a i))
    (fun i => by
      have m := Riccati.le_mul_left K P (a i) _ _ (ha i) (hS i)
      rw [show K.mul (a i) B = K.mul B (a i) by lib_ring] at m
      exact m) l
  rw [lsum_mul_left K B a l] at s
  have m := Riccati.le_mul_left K P (lsum K a l) _ _ (lsum_nn K P a ha l) s
  refine le_trans' K P _ _ _ w (le_trans' K P _ _ _ m ⟨K.zero, P.nn_zero, ?_⟩)
  unfold sq; lib_ring

/-- **The stretching bound.** -/
theorem stretch (P : Cone K) (a b c : I → R) (σ : I → I → I) (C : R) (l : List I) (ha : ∀ i, P.nn (a i))
    (hC : ∀ p, Le K P (lsum K (fun q => sq K (c (σ p q))) l) C) :
    Le K P (sq K (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (b q) (c (σ p q))) l)) l))
      (K.mul (sq K (lsum K a l)) (K.mul (lsum K (fun q => sq K (b q)) l) C)) := by
  apply triad_linf K P a _ _ l ha
  intro p
  exact le_trans' K P _ _ _ (cs_sum K P b (fun q => c (σ p q)) l)
    (Riccati.le_mul_left K P _ _ _ (lsum_nn K P _ (fun q => P.nn_sq (b q)) l) (hC p))

end TriadLinf

#print axioms TriadLinf.wdev_eq
#print axioms TriadLinf.wcs
#print axioms TriadLinf.triad_linf
#print axioms TriadLinf.stretch
