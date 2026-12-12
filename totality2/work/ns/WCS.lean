/-
  ns/WCS.lean — T37 cycle 1131 (goal G737): weighted Cauchy–Schwarz for telescoping sums, over any commutative ring
  with a nonnegative cone. For weights m_j, im_j ≥ 0 with m_j·im_j = 1:
    cross      Σ_{i<n} m_i m (im_i d_i − im d)² = m·Σ im_i d_i² − 2d·Σ d_i + im d²·Σ m_i     (m·im = 1)
    wcs        (Σ_{j<n} d_j)² ≤ (Σ_{j<n} m_j)·(Σ_{j<n} im_j d_j²)                         (weighted Lagrange)
    wcs_form   Σ_r μ_r|Σ_{j<n} d_{j,r}|² ≤ (Σ_j m_j)·Σ_j im_j·Σ_r μ_r|d_{j,r}|²         (μ_r ≥ 0)
  With m_j = (3/4)^j and step-size errors ≤ C·k₀2^{−j} this sums a dyadic Cauchy sequence without square roots (G736).

  Lean 4 core plus NSChain (sumN), ns/TimeLipN (lsum_sumN, sumN_add3), ns/ForceBound (lsum_le), lib/RingTac.
-/
import ns.TimeLipN
import ns.AbelCount

namespace WCS
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff TimeLipN

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem cross (mw imw d : Nat → R) (m im e : R) (hmi : ∀ i, K.mul (mw i) (imw i) = K.one) (hm : K.mul m im = K.one) : ∀ n,
    sumN K (fun i => K.mul (K.mul (mw i) m) (K.mul (K.add (K.mul (imw i) (d i)) (K.neg (K.mul im e)))
        (K.add (K.mul (imw i) (d i)) (K.neg (K.mul im e))))) n
      = K.add (K.add (K.mul m (sumN K (fun i => K.mul (imw i) (K.mul (d i) (d i))) n))
          (K.neg (K.mul (K.add e e) (sumN K d n)))) (K.mul (K.mul im (K.mul e e)) (sumN K mw n))
  | 0 => by
    show K.zero = K.add (K.add (K.mul m K.zero) (K.neg (K.mul (K.add e e) K.zero))) (K.mul (K.mul im (K.mul e e)) K.zero)
    lib_ring
  | n + 1 => by
    show K.add (sumN K (fun i => K.mul (K.mul (mw i) m) (K.mul (K.add (K.mul (imw i) (d i)) (K.neg (K.mul im e)))
        (K.add (K.mul (imw i) (d i)) (K.neg (K.mul im e))))) n)
        (K.mul (K.mul (mw n) m) (K.mul (K.add (K.mul (imw n) (d n)) (K.neg (K.mul im e))) (K.add (K.mul (imw n) (d n)) (K.neg (K.mul im e)))))
      = K.add (K.add (K.mul m (K.add (sumN K (fun i => K.mul (imw i) (K.mul (d i) (d i))) n) (K.mul (imw n) (K.mul (d n) (d n)))))
          (K.neg (K.mul (K.add e e) (K.add (sumN K d n) (d n))))) (K.mul (K.mul im (K.mul e e)) (K.add (sumN K mw n) (mw n)))
    rw [cross mw imw d m im e hmi hm n]
    have h1 := hmi n
    generalize sumN K (fun i => K.mul (imw i) (K.mul (d i) (d i))) n = W at *
    generalize sumN K d n = S at *
    generalize sumN K mw n = M at *
    generalize mw n = a at h1 ⊢
    generalize imw n = ia at h1 ⊢
    generalize d n = x
    calc _ = K.add (K.add (K.add (K.mul m W) (K.neg (K.mul (K.add e e) S))) (K.mul (K.mul im (K.mul e e)) M))
          (K.add (K.add (K.mul (K.mul (K.mul m ia) (K.mul x x)) (K.mul a ia))
            (K.neg (K.mul (K.mul (K.add x x) e) (K.mul (K.mul a ia) (K.mul m im)))))
            (K.mul (K.mul a (K.mul im (K.mul e e))) (K.mul m im))) := by lib_ring
      _ = K.add (K.add (K.add (K.mul m W) (K.neg (K.mul (K.add e e) S))) (K.mul (K.mul im (K.mul e e)) M))
          (K.add (K.add (K.mul (K.mul (K.mul m ia) (K.mul x x)) K.one)
            (K.neg (K.mul (K.mul (K.add x x) e) (K.mul K.one K.one))))
            (K.mul (K.mul a (K.mul im (K.mul e e))) K.one)) := by rw [h1, hm]
      _ = _ := by lib_ring

theorem sumN_nn (f : Nat → R) (h : ∀ i, P.nn (f i)) : ∀ n, P.nn (sumN K f n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (sumN_nn f h n) (h n)

theorem wcs (mw imw d : Nat → R) (hmw : ∀ i, P.nn (mw i)) (hmi : ∀ i, K.mul (mw i) (imw i) = K.one) : ∀ n,
    Le K P (K.mul (sumN K d n) (sumN K d n))
      (K.mul (sumN K mw n) (sumN K (fun i => K.mul (imw i) (K.mul (d i) (d i))) n))
  | 0 => ⟨K.zero, P.nn_zero, by show K.add (K.mul K.zero K.zero) K.zero = K.mul K.zero K.zero; lib_ring⟩
  | n + 1 => by
    have ih := wcs mw imw d hmw hmi n
    have cr := cross K mw imw d (mw n) (imw n) (d n) hmi (hmi n) n
    cases ih with
    | intro D hD =>
      refine ⟨K.add D (sumN K (fun i => K.mul (K.mul (mw i) (mw n)) (K.mul (K.add (K.mul (imw i) (d i)) (K.neg (K.mul (imw n) (d n))))
          (K.add (K.mul (imw i) (d i)) (K.neg (K.mul (imw n) (d n)))))) n),
        P.nn_add _ _ hD.1 (sumN_nn K P _ (fun i => P.nn_mul _ _ (P.nn_mul _ _ (hmw i) (hmw n)) (P.nn_sq _)) n), ?_⟩
      rw [cr]
      show K.add (K.mul (K.add (sumN K d n) (d n)) (K.add (sumN K d n) (d n))) _
        = K.mul (K.add (sumN K mw n) (mw n)) (K.add (sumN K (fun i => K.mul (imw i) (K.mul (d i) (d i))) n) (K.mul (imw n) (K.mul (d n) (d n))))
      have key := hD.2
      have h1 := hmi n
      generalize sumN K (fun i => K.mul (imw i) (K.mul (d i) (d i))) n = W at *
      generalize sumN K d n = S at *
      generalize sumN K mw n = M at *
      generalize mw n = a at h1 ⊢
      generalize imw n = ia at h1 ⊢
      generalize d n = x
      calc _ = K.add (K.add (K.mul S S) D) (K.add (K.add (K.mul K.one (K.mul x x)) (K.mul a W)) (K.mul (K.mul ia (K.mul x x)) M)) := by lib_ring
        _ = K.add (K.mul M W) (K.add (K.add (K.mul (K.mul a ia) (K.mul x x)) (K.mul a W)) (K.mul (K.mul ia (K.mul x x)) M)) := by rw [key, h1]
        _ = _ := by lib_ring

theorem wcs3 (mw imw : Nat → R) (hmw : ∀ i, P.nn (mw i)) (hmi : ∀ i, K.mul (mw i) (imw i) = K.one)
    (d : Nat → V3 R) (n : Nat) :
    Le K P (dot3 K (V3.mk (sumN K (fun j => (d j).x) n) (sumN K (fun j => (d j).y) n) (sumN K (fun j => (d j).z) n))
        (V3.mk (sumN K (fun j => (d j).x) n) (sumN K (fun j => (d j).y) n) (sumN K (fun j => (d j).z) n)))
      (K.mul (sumN K mw n) (sumN K (fun j => K.mul (imw j) (dot3 K (d j) (d j))) n)) := by
  have cx := wcs K P mw imw (fun j => (d j).x) hmw hmi n
  have cy := wcs K P mw imw (fun j => (d j).y) hmw hmi n
  have cz := wcs K P mw imw (fun j => (d j).z) hmw hmi n
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  refine le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩
  have e := sumN_add3 K (fun j => K.mul (imw j) (K.mul (d j).x (d j).x)) (fun j => K.mul (imw j) (K.mul (d j).y (d j).y))
    (fun j => K.mul (imw j) (K.mul (d j).z (d j).z)) n
  have e2 : sumN K (fun j => K.mul (imw j) (dot3 K (d j) (d j))) n
      = sumN K (fun j => K.add (K.add (K.mul (imw j) (K.mul (d j).x (d j).x)) (K.mul (imw j) (K.mul (d j).y (d j).y)))
          (K.mul (imw j) (K.mul (d j).z (d j).z))) n := by
    apply AbelCount.sumN_congr; intro j
    show K.mul (imw j) (K.add (K.add (K.mul (d j).x (d j).x) (K.mul (d j).y (d j).y)) (K.mul (d j).z (d j).z)) = _
    lib_ring
  rw [e2, ← e]
  show K.add (K.add (K.add (K.mul (sumN K mw n) _) (K.mul (sumN K mw n) _)) (K.mul (sumN K mw n) _)) K.zero = _
  generalize sumN K mw n = M
  lib_ring

theorem sumN_mul_l (c : R) (f : Nat → R) : ∀ n, K.mul c (sumN K f n) = sumN K (fun j => K.mul c (f j)) n
  | 0 => by show K.mul c K.zero = K.zero; lib_ring
  | n + 1 => by
    show K.mul c (K.add (sumN K f n) (f n)) = K.add (sumN K (fun j => K.mul c (f j)) n) (K.mul c (f n))
    rw [← sumN_mul_l c f n]; lib_ring

/-- the vector sum Σ_{j<n} d_j at mode r -/
def vs {I : Type} (d : Nat → I → V3 R) (n : Nat) (r : I) : V3 R :=
  V3.mk (sumN K (fun j => (d j r).x) n) (sumN K (fun j => (d j r).y) n) (sumN K (fun j => (d j r).z) n)

theorem wcs_form {I : Type} (l : List I) (μ : I → R) (hμ : ∀ r, P.nn (μ r)) (mw imw : Nat → R) (hmw : ∀ i, P.nn (mw i))
    (hmi : ∀ i, K.mul (mw i) (imw i) = K.one) (d : Nat → I → V3 R) (n : Nat) :
    Le K P (lsum K (fun r => K.mul (μ r) (dot3 K (vs K d n r) (vs K d n r))) l)
      (K.mul (sumN K mw n) (sumN K (fun j => K.mul (imw j) (lsum K (fun r => K.mul (μ r) (dot3 K (d j r) (d j r))) l)) n)) := by
  have t := lsum_le K P _ _ (fun r => le_mul_nn K P (μ r) _ _ (hμ r) (wcs3 K P mw imw hmw hmi (fun j => d j r) n)) l
  refine le_trans' K P _ _ _ t ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero']
  have e1 : lsum K (fun r => K.mul (μ r) (K.mul (sumN K mw n) (sumN K (fun j => K.mul (imw j) (dot3 K (d j r) (d j r))) n))) l
      = K.mul (sumN K mw n) (lsum K (fun r => sumN K (fun j => K.mul (imw j) (K.mul (μ r) (dot3 K (d j r) (d j r)))) n) l) := by
    rw [← lsum_mul_left]
    refine lsum_ext K _ _ (fun r => ?_) l
    show K.mul (μ r) (K.mul (sumN K mw n) (sumN K (fun j => K.mul (imw j) (dot3 K (d j r) (d j r))) n))
      = K.mul (sumN K mw n) (sumN K (fun j => K.mul (imw j) (K.mul (μ r) (dot3 K (d j r) (d j r)))) n)
    have e := sumN_mul_l K (μ r) (fun j => K.mul (imw j) (dot3 K (d j r) (d j r))) n
    have e' : sumN K (fun j => K.mul (μ r) (K.mul (imw j) (dot3 K (d j r) (d j r)))) n
        = sumN K (fun j => K.mul (imw j) (K.mul (μ r) (dot3 K (d j r) (d j r)))) n :=
      AbelCount.sumN_congr K _ _ (fun j => by lib_ring) n
    rw [← e', ← e]
    generalize sumN K mw n = M
    generalize sumN K (fun j => K.mul (imw j) (dot3 K (d j r) (d j r))) n = W
    lib_ring
  rw [e1, lsum_sumN K (fun r j => K.mul (imw j) (K.mul (μ r) (dot3 K (d j r) (d j r)))) l n]
  have e2 : sumN K (fun j => lsum K (fun r => K.mul (imw j) (K.mul (μ r) (dot3 K (d j r) (d j r)))) l) n
      = sumN K (fun j => K.mul (imw j) (lsum K (fun r => K.mul (μ r) (dot3 K (d j r) (d j r))) l)) n :=
    AbelCount.sumN_congr K _ _ (fun j => by rw [lsum_mul_left]) n
  rw [e2]

end Gen

end WCS

#print axioms WCS.cross
#print axioms WCS.sumN_nn
#print axioms WCS.wcs
#print axioms WCS.wcs3
#print axioms WCS.sumN_mul_l
#print axioms WCS.wcs_form
