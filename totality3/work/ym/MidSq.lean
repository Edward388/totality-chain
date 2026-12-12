/-
  ym/MidSq — T45, G69: for a v-good list the Cauchy square is at most (N+1) times its middle product:
    (X ⋆ X)_{2P+e} ≤ (2P+e+1) · x_P x_{P+e}   (e ≤ 1).
  Gap minors x_j x_{j+d+2} ≤ x_{j+1} x_{j+d+1} (G61Minor.minor on the support, zero above it), the chain
  x_i x_{i+2k+e} ≤ x_{i+k} x_{i+k+e}, and the recursion (x0 :: Y)⋆(x0 :: Y) at N + 2 = 2 x0 y_{N+1} + (Y ⋆ Y)_N.
  Lean 4 core only, no axioms.
-/
import ym.TailSq
import ym.VGoodLC
import ym.G61Minor
import ym.AInd

namespace MidSq

open YMChain SU2Haar SU2Char Fusion MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **gap minors of a v-good list, all indices** -/
theorem gap (X : List R) (hg : L1Full.Good K O X) (d j : Nat) :
    O.le (K.mul (co K X j) (co K X (j + d + 2))) (K.mul (co K X (j + 1)) (co K X (j + d + 1))) := by
  cases X with
  | nil => exact O.le_refl _
  | cons x Y =>
    cases Nat.lt_or_ge Y.length (j + d + 1) with
    | inl h =>
      have z : co K (x :: Y) (j + d + 2) = K.zero := HeatLR.co_out K (x :: Y) (j + d + 2) (Nat.le_succ_of_le h)
      rw [z, show K.mul (co K (x :: Y) j) K.zero = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (hg.1 _) (hg.1 _)
    | inr h =>
      exact G61Minor.minor K O (co K (x :: Y)) Y.length hg.1
        (fun i hi => hg.2.1 i (Nat.lt_succ_of_le hi)) (VGoodLC.good_lc K O (x :: Y) hg) d j h

/-- **outer products are at most the middle product** -/
theorem chain (X : List R) (hg : L1Full.Good K O X) (e : Nat) :
    ∀ k i, O.le (K.mul (co K X i) (co K X (i + k + k + e))) (K.mul (co K X (i + k)) (co K X (i + k + e)))
  | 0, i => O.le_refl _
  | k + 1, i => by
    have g := gap K O X hg (k + k + e) i
    have ih := chain X hg e k (i + 1)
    have g' : O.le (K.mul (co K X i) (co K X (i + (k + 1) + (k + 1) + e))) (K.mul (co K X (i + 1)) (co K X (i + 1 + k + k + e))) := by
      rw [show i + (k + 1) + (k + 1) + e = i + (k + k + e) + 2 by lib_nat, show i + 1 + k + k + e = i + (k + k + e) + 1 by lib_nat]
      exact g
    have ih' : O.le (K.mul (co K X (i + 1)) (co K X (i + 1 + k + k + e))) (K.mul (co K X (i + (k + 1))) (co K X (i + (k + 1) + e))) := by
      rw [show i + (k + 1) + e = i + 1 + k + e by lib_nat, show i + (k + 1) = i + 1 + k by lib_nat]
      exact ih
    exact O.le_trans _ _ _ g' ih'

theorem dot_dl : ∀ (Y : List R) (t : Nat), dot K 0 Y (fun s => cN K (dl s t)) = co K Y t
  | [], _ => rfl
  | y :: Y, 0 => by
    show K.add (K.mul y (cN K 1)) (dot K 1 Y (fun s => cN K (dl s 0))) = y
    rw [TailSq.dot_one K]
    have z : dot K 0 Y (fun i => cN K (dl (i + 1) 0)) = K.zero :=
      BondLCBig.dot_zero_of K Y 0 _ (fun _ _ _ => rfl)
    rw [z]
    show K.add (K.mul y (K.add K.one K.zero)) K.zero = y
    lib_ring
  | y :: Y, t + 1 => by
    show K.add (K.mul y (cN K 0)) (dot K 1 Y (fun s => cN K (dl s (t + 1)))) = co K Y t
    rw [TailSq.dot_one K]
    show K.add (K.mul y K.zero) (dot K 0 Y (fun s => cN K (dl s t))) = co K Y t
    rw [dot_dl Y t]
    lib_ring

theorem dot_smul (c : R) (g : Nat → R) : ∀ (Y : List R) (m : Nat),
    dot K m Y (fun j => K.mul c (g j)) = K.mul c (dot K m Y g)
  | [], _ => by show K.zero = K.mul c K.zero; lib_ring
  | y :: Y, m => by
    show K.add (K.mul y (K.mul c (g m))) (dot K (m + 1) Y (fun j => K.mul c (g j)))
      = K.mul c (K.add (K.mul y (g m)) (dot K (m + 1) Y g))
    rw [dot_smul c g Y (m + 1)]; lib_ring

/-- the Cauchy square two steps up -/
theorem sq_cons2 (x0 : R) (Y : List R) (n : Nat) :
    TailSq.sqc K (x0 :: Y) (n + 2) = K.add (K.add (K.mul x0 (co K Y (n + 1))) (K.mul x0 (co K Y (n + 1)))) (TailSq.sqc K Y n) := by
  unfold TailSq.sqc
  rw [TailSq.expand K x0 Y (fun j s => cN K (dl (j + s) (n + 2)))]
  have a1 : dot K 0 Y (fun s => cN K (dl (0 + (s + 1)) (n + 2))) = co K Y (n + 1) := by
    rw [← dot_dl K Y (n + 1)]
    apply SU2Char.dot_ext K; intro s; rw [Nat.zero_add]; rfl
  have a2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl (j + 1 + 0) (n + 2))))
        (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) (n + 2)))))
      = K.add (K.mul x0 (co K Y (n + 1))) (dot K 0 Y (fun j => dot K 0 Y (fun s => cN K (dl (j + s) n)))) := by
    rw [← dot_dl K Y (n + 1), ← dot_smul K, ← TailSq.dot_fadd K]
    apply SU2Char.dot_ext K; intro j
    apply congrArg (K.add _)
    apply SU2Char.dot_ext K; intro s
    rw [show j + 1 + (s + 1) = j + s + 2 by lib_nat]
    rfl
  rw [a1, a2]
  show K.add (K.mul x0 (K.add (K.mul x0 K.zero) (co K Y (n + 1)))) _ = _
  lib_ring

theorem sq_zero (x0 : R) (Y : List R) : TailSq.sqc K (x0 :: Y) 0 = K.mul x0 x0 := by
  unfold TailSq.sqc
  rw [TailSq.expand K x0 Y (fun j s => cN K (dl (j + s) 0))]
  have a1 : dot K 0 Y (fun s => cN K (dl (0 + (s + 1)) 0)) = K.zero :=
    BondLCBig.dot_zero_of K Y 0 _ (fun s _ _ => by rw [Nat.zero_add]; rfl)
  have a2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl (j + 1 + 0) 0)))
      (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) 0)))) = K.zero := by
    apply BondLCBig.dot_zero_of K Y 0 _
    intro j _ _
    have z : dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) 0)) = K.zero :=
      BondLCBig.dot_zero_of K Y 0 _ (fun s _ _ => by rw [show j + 1 + (s + 1) = j + s + 1 + 1 by lib_nat]; rfl)
    show K.add (K.mul x0 (cN K 0)) (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) 0))) = K.zero
    rw [z]; show K.add (K.mul x0 K.zero) K.zero = K.zero; lib_ring
  rw [a1, a2]
  show K.add (K.mul x0 (K.add (K.mul x0 (K.add K.one K.zero)) K.zero)) K.zero = _
  lib_ring

theorem sq_one (x0 : R) (Y : List R) :
    TailSq.sqc K (x0 :: Y) 1 = K.add (K.mul x0 (co K Y 0)) (K.mul x0 (co K Y 0)) := by
  unfold TailSq.sqc
  rw [TailSq.expand K x0 Y (fun j s => cN K (dl (j + s) 1))]
  have a1 : dot K 0 Y (fun s => cN K (dl (0 + (s + 1)) 1)) = co K Y 0 := by
    rw [← dot_dl K Y 0]
    apply SU2Char.dot_ext K; intro s; rw [Nat.zero_add]; rfl
  have a2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl (j + 1 + 0) 1)))
      (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) 1)))) = K.mul x0 (co K Y 0) := by
    rw [← dot_dl K Y 0, ← dot_smul K]
    apply SU2Char.dot_ext K; intro j
    have z : dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) 1)) = K.zero :=
      BondLCBig.dot_zero_of K Y 0 _ (fun s _ _ => by rw [show j + 1 + (s + 1) = j + s + 1 + 1 by lib_nat]; rfl)
    show K.add (K.mul x0 (cN K (dl j 0))) (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) 1))) = _
    rw [z]; lib_ring
  rw [a1, a2]
  show K.add (K.mul x0 (K.add (K.mul x0 K.zero) (co K Y 0))) _ = _
  lib_ring

/-- **(X ⋆ X)_{2P+e} ≤ (2P+e+1) x_P x_{P+e}** for v-good X, e ≤ 1 -/
theorem mid (e : Nat) (he : e ≤ 1) : ∀ (P : Nat) (X : List R), L1Full.Good K O X →
    O.le (TailSq.sqc K X (P + P + e)) (K.mul (LibRing.castN K (P + P + e + 1)) (K.mul (co K X P) (co K X (P + e))))
  | _, [], _ => by
    show O.le K.zero (K.mul _ (K.mul K.zero K.zero))
    rw [show K.mul (LibRing.castN K _) (K.mul K.zero K.zero) = K.zero by lib_ring]; exact O.le_refl _
  | 0, x0 :: Y, _ => by
    cases e with
    | zero =>
      rw [show (0 + 0 + 0 : Nat) = 0 from rfl, sq_zero K x0 Y]
      apply TripleE.le_of_eq' K O
      show _ = K.mul (K.add K.one K.zero) (K.mul x0 x0)
      lib_ring
    | succ e =>
      cases e with
      | zero =>
        rw [show (0 + 0 + 1 : Nat) = 1 from rfl, sq_one K x0 Y]
        apply TripleE.le_of_eq' K O
        show _ = K.mul (K.add K.one (K.add K.one K.zero)) (K.mul x0 (co K Y 0))
        lib_ring
      | succ e => exact absurd he (Nat.not_succ_le_zero _ ∘ Nat.le_of_succ_le_succ)
  | P + 1, x0 :: Y, hg => by
    have hY := AInd.good_tail K O x0 Y hg
    have ih := mid e he P Y hY
    have ch := chain K O (x0 :: Y) hg e (P + 1) 0
    rw [show 0 + (P + 1) + (P + 1) + e = P + P + e + 1 + 1 by lib_nat,
      show 0 + (P + 1) = P + 1 by lib_nat, show P + 1 + e = P + e + 1 by lib_nat] at ch
    -- ch : x0 · y_{P+P+e+1} ≤ y_P · y_{P+e}
    have ch' : O.le (K.mul x0 (co K Y (P + P + e + 1))) (K.mul (co K Y P) (co K Y (P + e))) := ch
    rw [show P + 1 + (P + 1) + e = P + P + e + 2 by lib_nat, sq_cons2 K x0 Y (P + P + e),
      show P + P + e + 2 + 1 = P + P + e + 1 + 1 + 1 by lib_nat, show P + 1 + e = P + e + 1 by lib_nat]
    show O.le _ (K.mul (K.add K.one (K.add K.one (LibRing.castN K (P + P + e + 1)))) (K.mul (co K Y P) (co K Y (P + e))))
    have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ ch' ch') ih
    refine O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_)
    lib_ring

end MidSq

#print axioms MidSq.gap
#print axioms MidSq.chain
#print axioms MidSq.dot_dl
#print axioms MidSq.dot_smul
#print axioms MidSq.sq_cons2
#print axioms MidSq.sq_zero
#print axioms MidSq.sq_one
#print axioms MidSq.mid
