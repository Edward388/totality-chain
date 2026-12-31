/-
  lang/SCBFourTensor — SC_MAP step S11-B6 (Fourier route): the Fourier map of a product is the tensor product of the
  Fourier maps. On the Künneth basis s ++ t of A × B (lang/SCBExtApp, lang/SCBExtKun), with F of lang/SCBFourSg:
      par (s ++ t) = par s ⊕ par t,   cn (p ⊕ q) (x y) = (cn p x)(cn q y)                          (par_app, cn_mul2)
      Φ(u ++ v) = f(u) k(v)  ⇒  (F Φ)(s ++ t) = (F f)(s) · (F k)(t)                                 (four_tensor)
  so F_(A × B) = F_A ⊗ F_B, as for the Fourier–Mukai transform (the Poincaré bundle of A × B is the exterior product).
  This reduces the algebraicity of F (B6, open) for products to the factors.
    bx_false, bx_assoc, par_app, cn_mul2, four_tensor
  Lean 4 core plus lang/SCBFourTop and lang/SCBExtApp; proofs by hand, no axioms.
-/
import lang.SCBFourTop
import lang.SCBExtApp

namespace SCBFourTensor

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBFourSg SCBFourPD SCBExtApp

theorem bx_false : ∀ b : Bool, bx false b = b
  | true => rfl
  | false => rfl

theorem bx_assoc : ∀ a b c : Bool, bx (bx a b) c = bx a (bx b c)
  | true, true, true => rfl
  | true, true, false => rfl
  | true, false, true => rfl
  | true, false, false => rfl
  | false, true, true => rfl
  | false, true, false => rfl
  | false, false, true => rfl
  | false, false, false => rfl

/-- **the parity of a concatenation.** -/
theorem par_app (t : List Nat) : ∀ s : List Nat, par (s ++ t) = bx (par s) (par t)
  | [] => (bx_false (par t)).symm
  | d :: s => by
    show bx (ep d) (par (s ++ t)) = bx (bx (ep d) (par s)) (par t)
    rw [par_app t s, bx_assoc]

section
variable {R : Type} (K : CRing R)

theorem cn_mul2 : ∀ (p q : Bool) (x y : R), cn K (bx p q) (K.mul x y) = K.mul (cn K p x) (cn K q y)
  | true, true, x, y => by
    show K.mul x y = K.mul (K.neg x) (K.neg y)
    lib_ring
  | true, false, x, y => by
    show K.neg (K.mul x y) = K.mul (K.neg x) y
    lib_ring
  | false, true, x, y => by
    show K.neg (K.mul x y) = K.mul x (K.neg y)
    lib_ring
  | false, false, _, _ => rfl

/-- **F_(A × B) = F_A ⊗ F_B.** -/
theorem four_tensor (g1 g2 : Nat) (f k Φ : List Nat → R)
    (hΦ : ∀ u v, Valid g1 u → Valid g2 v → Φ (u ++ v) = K.mul (f u) (k v))
    (s t : List Nat) (hs : Valid g1 s) (ht : Valid g2 t) :
    Fs K Φ (s ++ t) = K.mul (Fs K f s) (Fs K k t) := by
  have hp : phs (s ++ t) = phs s ++ phs t := by
    rw [phs_sig (s ++ t), phs_sig s, phs_sig t, sig_app]
  have hvs : Valid g1 (phs s) := by
    rw [phs_sig s]
    exact sig_valid g1 s hs
  have hvt : Valid g2 (phs t) := by
    rw [phs_sig t]
    exact sig_valid g2 t ht
  show cn K (par (phs (s ++ t))) (Φ (phs (s ++ t)))
    = K.mul (cn K (par (phs s)) (f (phs s))) (cn K (par (phs t)) (k (phs t)))
  rw [hp, hΦ _ _ hvs hvt, par_app]
  exact cn_mul2 K _ _ _ _

end

end SCBFourTensor

#print axioms SCBFourTensor.bx_false
#print axioms SCBFourTensor.bx_assoc
#print axioms SCBFourTensor.par_app
#print axioms SCBFourTensor.cn_mul2
#print axioms SCBFourTensor.four_tensor
