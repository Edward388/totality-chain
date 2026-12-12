/-
  ym/TailBig — T45, G56e-4b5 [T1], large L: once G_e = −φ_S(S+e) is nonincreasing and convex from e = 1
  (L ≳ 1/(4s)), the j = 0 tail is at least its first difference G_1:
      alt_shift  Alt_{n+1}(H) = H_0 − Alt_n(H ∘ succ)
      alt_neg    Alt_n(−H) = −Alt_n(H)
      tj0_big    −ΔG_{i+1} ≥ 0 nonincreasing  ⇒  G_1 ≤ T_σ,n+1(φ_S)
  Lean 4 core only, no axioms.
-/
import ym.TailJ0
import ym.BooleBnd
import ym.BTail3

namespace TailBig

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem alt_shift (H : Nat → R) : ∀ n,
    BooleAlt.alt K H (n + 1) = K.add (H 0) (K.neg (BooleAlt.alt K (fun i => H (i + 1)) n))
  | 0 => by
    show K.add K.zero (K.mul (AltSplit.sgn K 0) (H 0)) = K.add (H 0) (K.neg K.zero)
    show K.add K.zero (K.mul K.one (H 0)) = K.add (H 0) (K.neg K.zero)
    lib_ring
  | n + 1 => by
    have ih := alt_shift H n
    show K.add (BooleAlt.alt K H (n + 1)) (K.mul (AltSplit.sgn K (n + 1)) (H (n + 1)))
      = K.add (H 0) (K.neg (K.add (BooleAlt.alt K (fun i => H (i + 1)) n) (K.mul (AltSplit.sgn K n) (H (n + 1)))))
    rw [ih, AltSplit.sgn_succ]
    generalize BooleAlt.alt K (fun i => H (i + 1)) n = A
    generalize AltSplit.sgn K n = t
    lib_ring

theorem alt_neg (H : Nat → R) : ∀ n, BooleAlt.alt K (fun i => K.neg (H i)) n = K.neg (BooleAlt.alt K H n)
  | 0 => by
    show K.zero = K.neg K.zero
    lib_ring
  | n + 1 => by
    have ih := alt_neg H n
    show K.add (BooleAlt.alt K (fun i => K.neg (H i)) n) (K.mul (AltSplit.sgn K n) (K.neg (H n)))
      = K.neg (K.add (BooleAlt.alt K H n) (K.mul (AltSplit.sgn K n) (H n)))
    rw [ih]
    generalize BooleAlt.alt K H n = A
    generalize AltSplit.sgn K n = t
    lib_ring

theorem tj0_big (O : ORing K) (h : Nat → R) (σ : Nat)
    (hnn : ∀ i, O.le K.zero (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (i + 1))))
    (hdec : ∀ i, O.le (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (i + 1 + 1)))
      (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (i + 1)))) (n : Nat) :
    O.le (TailJ0.Gj K h σ 1) (AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ (n + 1)) := by
  rw [TailJ0.tl_dlt, alt_shift]
  have b := (BooleBnd.alt_bnd K O (fun i => K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (i + 1))) hdec hnn n).1
  rw [alt_neg] at b
  have g0 := TailJ0.G0 K h σ
  have e : BooleAlt.dlt K (TailJ0.Gj K h σ) 0 = K.add (TailJ0.Gj K h σ 1) (K.neg (TailJ0.Gj K h σ 0)) := rfl
  rw [e, g0]
  generalize BooleAlt.alt K (fun i => BooleAlt.dlt K (TailJ0.Gj K h σ) (i + 1)) n = A at b ⊢
  generalize TailJ0.Gj K h σ 1 = g1
  exact BTail3.le_add_nn K O _ _ _ (by lib_ring) b

end TailBig

#print axioms TailBig.alt_shift
#print axioms TailBig.alt_neg
#print axioms TailBig.tj0_big
