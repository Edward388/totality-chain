/-
  lang/SCBLamProd — SC_MAP step S11-B4c-2f: the Lefschetz Λ of X × Y is the sum Λ_X ⊗ 1 + 1 ⊗ Λ_Y, hence
  algebraic, under hard Lefschetz for X × Y (taken as a hypothesis, no sorry). On coordinate vectors (as in
  lang/SCBLamHL) let L1, Λ1, H1 be the operators of the first factor and L2, Λ2, H2 those of the second, with
  [L1, Λ1] = H1, [L2, Λ2] = H2 and the mixed pairs commuting. The sum of operators (addOp) is additive
  (lin_addOp) and
      [L1 + L2, Λ1 + Λ2] = H1 + H2                                                               (comm_sum)
  (the first sl2 relation of lang/SCBProd.sl2_sum, here pointwise for additive operators); Λ1 + Λ2 has weight −2
  and kills the weights 0 and 1 when Λ1 and Λ2 do (wt_sum, low_sum). So by lang/SCBLamAll.lam_unique_all the
  Lefschetz operator Λ of L = L1 + L2 agrees with Λ1 + Λ2 on every vector (lam_prod), and every class of operators
  closed under pointwise equality that contains Λ1 + Λ2 (the algebraic ones, lang/SCBTensor.alg_lsum) contains
  Λ (lam_prod_alg).
    addOp, lin_addOp, comm_sum, wt_sum, low_sum, lam_prod, lam_prod_alg
  Lean 4 core plus lang/SCBLamAll (lib_int); proofs by hand, no axioms.
-/
import lang.SCBLamAll

namespace SCBLamProd

open SCBLamHL SCBLamAll

/-- the sum of two operators. -/
def addOp {I : Type} (F G : (I → Int) → I → Int) : (I → Int) → I → Int := fun v i => F v i + G v i

theorem lin_addOp {I : Type} (F G : (I → Int) → I → Int) (hF : Lin F) (hG : Lin G) : Lin (addOp F G) where
  ext := fun a b h i => by
    show F a i + G a i = F b i + G b i
    rw [hF.ext a b h i, hG.ext a b h i]
  sub := fun a b i => by
    show F (fun j => a j - b j) i + G (fun j => a j - b j) i = (F a i + G a i) - (F b i + G b i)
    rw [hF.sub a b i, hG.sub a b i]
    lib_int

/-- **the commutator of the sums.** -/
theorem comm_sum {I : Type} (L1 L2 Λ1 Λ2 H1 H2 : (I → Int) → I → Int) (hL1 : Lin L1) (hL2 : Lin L2)
    (hΛ1 : Lin Λ1) (hΛ2 : Lin Λ2)
    (hc1 : ∀ v i, L1 (Λ1 v) i - Λ1 (L1 v) i = H1 v i) (hc2 : ∀ v i, L2 (Λ2 v) i - Λ2 (L2 v) i = H2 v i)
    (m1 : ∀ v i, L1 (Λ2 v) i = Λ2 (L1 v) i) (m2 : ∀ v i, L2 (Λ1 v) i = Λ1 (L2 v) i) (v : I → Int) (i : I) :
    addOp L1 L2 (addOp Λ1 Λ2 v) i - addOp Λ1 Λ2 (addOp L1 L2 v) i = addOp H1 H2 v i := by
  show L1 (fun j => Λ1 v j + Λ2 v j) i + L2 (fun j => Λ1 v j + Λ2 v j) i
      - (Λ1 (fun j => L1 v j + L2 v j) i + Λ2 (fun j => L1 v j + L2 v j) i) = H1 v i + H2 v i
  rw [lin_add L1 hL1 (Λ1 v) (Λ2 v) i, lin_add L2 hL2 (Λ1 v) (Λ2 v) i, lin_add Λ1 hΛ1 (L1 v) (L2 v) i,
    lin_add Λ2 hΛ2 (L1 v) (L2 v) i, m1 v i, m2 v i, ← hc1 v i, ← hc2 v i]
  lib_int

theorem wt_sum {I : Type} (wt : I → Nat) (Λ1 Λ2 : (I → Int) → I → Int)
    (hw1 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ2 v)) :
    ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (addOp Λ1 Λ2 v) := fun e v hv i hi => by
  show Λ1 v i + Λ2 v i = 0
  rw [hw1 e v hv i hi, hw2 e v hv i hi]
  rfl

theorem low_sum {I : Type} (wt : I → Nat) (Λ1 Λ2 : (I → Int) → I → Int)
    (h01 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v)) :
    ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (addOp Λ1 Λ2 v) := fun v hv i => by
  show Λ1 v i + Λ2 v i = 0
  rw [h01 v hv i, h02 v hv i]
  rfl

/-- **the Lefschetz Λ of the product is Λ1 + Λ2 under hard Lefschetz.** -/
theorem lam_prod {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N)
    (L1 L2 Λ1 Λ2 H1 H2 Λ : (I → Int) → I → Int) (hL1 : Lin L1) (hL2 : Lin L2) (hΛ1 : Lin Λ1) (hΛ2 : Lin Λ2)
    (hΛ : Lin Λ)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (addOp L1 L2 v))
    (hw1 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ2 v))
    (hw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ v))
    (h01 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v))
    (h0 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ v))
    (hc1 : ∀ v i, L1 (Λ1 v) i - Λ1 (L1 v) i = H1 v i) (hc2 : ∀ v i, L2 (Λ2 v) i - Λ2 (L2 v) i = H2 v i)
    (m1 : ∀ v i, L1 (Λ2 v) i = Λ2 (L1 v) i) (m2 : ∀ v i, L2 (Λ1 v) i = Λ1 (L2 v) i)
    (hc : ∀ v i, addOp L1 L2 (Λ v) i - Λ (addOp L1 L2 v) i = addOp H1 H2 v i)
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it (addOp L1 L2) k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it (addOp L1 L2) k u) y)
    (v : I → Int) : PEq (Λ v) (addOp Λ1 Λ2 v) :=
  lam_unique_all wt N hbd (addOp L1 L2) Λ (addOp Λ1 Λ2) (addOp H1 H2) (lin_addOp L1 L2 hL1 hL2) hΛ
    (lin_addOp Λ1 Λ2 hΛ1 hΛ2) hLw hw (wt_sum wt Λ1 Λ2 hw1 hw2) h0 (low_sum wt Λ1 Λ2 h01 h02) hc
    (comm_sum L1 L2 Λ1 Λ2 H1 H2 hL1 hL2 hΛ1 hΛ2 hc1 hc2 m1 m2) inj surj v

/-- **a class of operators closed under pointwise equality that contains Λ1 + Λ2 contains Λ.** -/
theorem lam_prod_alg {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N)
    (L1 L2 Λ1 Λ2 H1 H2 Λ : (I → Int) → I → Int) (hL1 : Lin L1) (hL2 : Lin L2) (hΛ1 : Lin Λ1) (hΛ2 : Lin Λ2)
    (hΛ : Lin Λ)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (addOp L1 L2 v))
    (hw1 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ2 v))
    (hw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ v))
    (h01 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v))
    (h0 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ v))
    (hc1 : ∀ v i, L1 (Λ1 v) i - Λ1 (L1 v) i = H1 v i) (hc2 : ∀ v i, L2 (Λ2 v) i - Λ2 (L2 v) i = H2 v i)
    (m1 : ∀ v i, L1 (Λ2 v) i = Λ2 (L1 v) i) (m2 : ∀ v i, L2 (Λ1 v) i = Λ1 (L2 v) i)
    (hc : ∀ v i, addOp L1 L2 (Λ v) i - Λ (addOp L1 L2 v) i = addOp H1 H2 v i)
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it (addOp L1 L2) k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it (addOp L1 L2) k u) y)
    (A : ((I → Int) → I → Int) → Prop) (hA : ∀ F G : (I → Int) → I → Int, (∀ v i, F v i = G v i) → A F → A G)
    (hsum : A (addOp Λ1 Λ2)) : A Λ :=
  hA (addOp Λ1 Λ2) Λ (fun v i => (lam_prod wt N hbd L1 L2 Λ1 Λ2 H1 H2 Λ hL1 hL2 hΛ1 hΛ2 hΛ hLw hw1 hw2 hw h01 h02 h0
    hc1 hc2 m1 m2 hc inj surj v i).symm) hsum

end SCBLamProd

#print axioms SCBLamProd.addOp
#print axioms SCBLamProd.lin_addOp
#print axioms SCBLamProd.comm_sum
#print axioms SCBLamProd.wt_sum
#print axioms SCBLamProd.low_sum
#print axioms SCBLamProd.lam_prod
#print axioms SCBLamProd.lam_prod_alg
