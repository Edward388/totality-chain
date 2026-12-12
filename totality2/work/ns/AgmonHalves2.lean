/-
  ns/AgmonHalves2.lean — T37 cycle 224 (goal G2, step 2): Agmon's two halves for the low and high mode lists.

  Lean 4 core plus ns/AgmonHalves, ns/Sobolev (sobolev), NSChain, lib/RingTac. lowL K = shells n < K, highL K M =
  shells K + 1 … K + M (concatenated). For x_i² ≤ ω_i, y_i² ≤ β_i:
    low_half    ω ≤ u_n² on shell n   ⇒  (Σ_{lowL} x y)² ≤ 26K · Σ_{lowL} β        (x = |k|^{-1}, y = |k||û|: Z)
    high_half   ω ≤ u_n⁴ on shell n   ⇒  (Σ_{highL} x y)² ≤ 26u_K · Σ_{highL} β     (x = |k|^{-2}, y = |k|²|û|: P)
  i.e. X_L² ≤ 26K·Z and X_H² ≤ 26u_K·P — the hypotheses hL, hH of LocalContSobolev (in the Cone order).
-/
import ns.AgmonHalves

namespace AgmonHalves2
open DetChain NSChain LibRing Basel Sobolev AgmonHalves

variable {R : Type} (K : CRing R) {I : Type}

def lowL (shell : Nat → List I) : Nat → List I
  | 0 => []
  | n + 1 => lowL shell n ++ shell n

def highL (shell : Nat → List I) (Kk : Nat) : Nat → List I
  | 0 => []
  | j + 1 => highL shell Kk j ++ shell (Kk + j + 1)

theorem lsum_append (f : I → R) : ∀ l1 l2 : List I, lsum K f (l1 ++ l2) = K.add (lsum K f l1) (lsum K f l2)
  | [], l2 => by show lsum K f l2 = K.add K.zero (lsum K f l2); lib_ring
  | x :: l1, l2 => by
    show K.add (f x) (lsum K f (l1 ++ l2)) = K.add (K.add (f x) (lsum K f l1)) (lsum K f l2)
    rw [lsum_append f l1 l2]; lib_ring

theorem lsum_lowL (f : I → R) (shell : Nat → List I) : ∀ n,
    lsum K f (lowL shell n) = sumN K (fun m => lsum K f (shell m)) n
  | 0 => rfl
  | n + 1 => by
    show lsum K f (lowL shell n ++ shell n) = K.add (sumN K (fun m => lsum K f (shell m)) n) (lsum K f (shell n))
    rw [lsum_append, lsum_lowL f shell n]

theorem lsum_highL (f : I → R) (shell : Nat → List I) (Kk : Nat) : ∀ j,
    lsum K f (highL shell Kk j) = sumN K (fun m => lsum K f (shell (Kk + m + 1))) j
  | 0 => rfl
  | j + 1 => by
    show lsum K f (highL shell Kk j ++ shell (Kk + j + 1))
      = K.add (sumN K (fun m => lsum K f (shell (Kk + m + 1))) j) (lsum K f (shell (Kk + j + 1)))
    rw [lsum_append, lsum_highL f shell Kk j]

/-- **Low half.** -/
theorem low_half (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (x y ω β : I → R) (Kk : Nat)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K P (ω i) (K.mul (u n) (u n)))
    (hx : ∀ i, Le K P (SumCS.sq K (x i)) (ω i)) (hy : ∀ i, Le K P (SumCS.sq K (y i)) (β i)) (hβ : ∀ i, P.nn (β i)) :
    Le K P (SumCS.sq K (lsum K (fun i => K.mul (x i) (y i)) (lowL shell Kk)))
      (K.mul (K.mul (cN K 26) (cN K Kk)) (lsum K β (lowL shell Kk))) := by
  apply sobolev K P x y ω β _ _ hx hy hβ
  rw [lsum_lowL]
  exact low_weights K P u hu shell ω Kk hlen hw

/-- **High half.** -/
theorem high_half (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (x y ω β : I → R) (Kk M : Nat)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K P (ω i) (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n))))
    (hx : ∀ i, Le K P (SumCS.sq K (x i)) (ω i)) (hy : ∀ i, Le K P (SumCS.sq K (y i)) (β i)) (hβ : ∀ i, P.nn (β i)) :
    Le K P (SumCS.sq K (lsum K (fun i => K.mul (x i) (y i)) (highL shell Kk M)))
      (K.mul (K.mul (cN K 26) (u Kk)) (lsum K β (highL shell Kk M))) := by
  apply sobolev K P x y ω β _ _ hx hy hβ
  rw [lsum_highL]
  exact high_weights K P u hu shell ω Kk M hlen hw

end AgmonHalves2

#print axioms AgmonHalves2.lsum_append
#print axioms AgmonHalves2.lsum_lowL
#print axioms AgmonHalves2.lsum_highL
#print axioms AgmonHalves2.low_half
#print axioms AgmonHalves2.high_half
