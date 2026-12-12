/-
  ym/R2aLin — T45, G56e-4b5 [T1] (R2a-6): linearity and pointwise congruence of the iterated difference and the
  alternating sum (no function extensionality):
      dltK_congr   (∀ e, G e = H e)  ⇒  Δ^kG_i = Δ^kH_i
      dltK_lin     Δ^k(a·F + b·H)_i = a·Δ^kF_i + b·Δ^kH_i
      alt_congr    (∀ i, f i = g i)  ⇒  Alt_n(f) = Alt_n(g)
      alt_lin      Alt_n(a·f + b·g) = a·Alt_n(f) + b·Alt_n(g)
      gq_lin       g[a·P₁ + b·P₂]_e = a·g[P₁]_e + b·g[P₂]_e     (R2aDiff.gq)
  Lean 4 core only, no axioms.
-/
import ym.R2aDiff

namespace R2aLin

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem dltK_congr (G H : Nat → R) (h : ∀ e, G e = H e) : ∀ k i, BooleAlt.dltK K G k i = BooleAlt.dltK K H k i
  | 0, i => h i
  | k + 1, i => by
    show K.add (BooleAlt.dltK K G k (i + 1)) (K.neg (BooleAlt.dltK K G k i))
      = K.add (BooleAlt.dltK K H k (i + 1)) (K.neg (BooleAlt.dltK K H k i))
    rw [dltK_congr G H h k (i + 1), dltK_congr G H h k i]

theorem dltK_lin (a b : R) (F H : Nat → R) : ∀ k i,
    BooleAlt.dltK K (fun e => K.add (K.mul a (F e)) (K.mul b (H e))) k i
      = K.add (K.mul a (BooleAlt.dltK K F k i)) (K.mul b (BooleAlt.dltK K H k i))
  | 0, i => rfl
  | k + 1, i => by
    show K.add (BooleAlt.dltK K (fun e => K.add (K.mul a (F e)) (K.mul b (H e))) k (i + 1))
        (K.neg (BooleAlt.dltK K (fun e => K.add (K.mul a (F e)) (K.mul b (H e))) k i))
      = K.add (K.mul a (K.add (BooleAlt.dltK K F k (i + 1)) (K.neg (BooleAlt.dltK K F k i))))
          (K.mul b (K.add (BooleAlt.dltK K H k (i + 1)) (K.neg (BooleAlt.dltK K H k i))))
    rw [dltK_lin a b F H k (i + 1), dltK_lin a b F H k i]
    generalize BooleAlt.dltK K F k (i + 1) = p
    generalize BooleAlt.dltK K F k i = r
    generalize BooleAlt.dltK K H k (i + 1) = s
    generalize BooleAlt.dltK K H k i = t
    lib_ring

theorem alt_congr (f g : Nat → R) (h : ∀ i, f i = g i) (n : Nat) : BooleAlt.alt K f n = BooleAlt.alt K g n :=
  sumN_ext K _ _ (fun i => by show K.mul (AltSplit.sgn K i) (f i) = K.mul (AltSplit.sgn K i) (g i); rw [h i]) n

theorem alt_lin (a b : R) (f g : Nat → R) : ∀ n,
    BooleAlt.alt K (fun i => K.add (K.mul a (f i)) (K.mul b (g i))) n
      = K.add (K.mul a (BooleAlt.alt K f n)) (K.mul b (BooleAlt.alt K g n))
  | 0 => by show K.zero = K.add (K.mul a K.zero) (K.mul b K.zero); lib_ring
  | n + 1 => by
    show K.add (BooleAlt.alt K (fun i => K.add (K.mul a (f i)) (K.mul b (g i))) n)
        (K.mul (AltSplit.sgn K n) (K.add (K.mul a (f n)) (K.mul b (g n))))
      = K.add (K.mul a (K.add (BooleAlt.alt K f n) (K.mul (AltSplit.sgn K n) (f n))))
          (K.mul b (K.add (BooleAlt.alt K g n) (K.mul (AltSplit.sgn K n) (g n))))
    rw [alt_lin a b f g n]
    generalize BooleAlt.alt K f n = p
    generalize BooleAlt.alt K g n = r
    generalize AltSplit.sgn K n = s
    lib_ring

theorem gq_lin (a b : R) (P₁ P₂ : Nat → R) (w q : R) (e : Nat) :
    R2aDiff.gq K (fun e => K.add (K.mul a (P₁ e)) (K.mul b (P₂ e))) w q e
      = K.add (K.mul a (R2aDiff.gq K P₁ w q e)) (K.mul b (R2aDiff.gq K P₂ w q e)) := by
  unfold R2aDiff.gq
  show K.mul (K.add (K.mul a (P₁ e)) (K.mul b (P₂ e))) (K.mul (pwR K w e) (pwR K q (e * e))) = _
  generalize P₁ e = p
  generalize P₂ e = r
  generalize pwR K w e = s
  generalize pwR K q (e * e) = t
  lib_ring

end R2aLin

#print axioms R2aLin.dltK_congr
#print axioms R2aLin.dltK_lin
#print axioms R2aLin.alt_congr
#print axioms R2aLin.alt_lin
#print axioms R2aLin.gq_lin
