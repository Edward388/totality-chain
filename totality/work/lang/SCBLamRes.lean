/-
  lang/SCBLamRes — SC_MAP step S11-B4c-2g: the Lefschetz Λ of X × Y acts like an algebraic correspondence, on the
  coordinates of lang/SCBDef (hard Lefschetz for X × Y a hypothesis, no sorry). Operators of lang/SCBDef act on
  vectors ℕ → ℤ and are compared below n = C.n only; the uniqueness of Λ (lang/SCBLamProd) is stated on vectors
  I → ℤ with I = {k // k < n}. The restriction res f of an operator f to I (extend a vector by 0 past n, read the
  first n coordinates) links the two: an operator F on I is algebraic (AlgRes) when it is the restriction of an
  operator acting like an algebraic correspondence (SCBDef.AlgOp). AlgRes is closed under pointwise equality
  (algRes_ext) and under sums when the algebraic Künneth matrices are (algRes_add, SCBDef.algOp_add). So by
  SCBLamProd.lam_prod_alg: if Λ1 = Λ_X ⊗ 1 and Λ2 = 1 ⊗ Λ_Y are algebraic, the Lefschetz Λ of L1 + L2 on X × Y is
  algebraic (lam_alg_prod).
    ext0, res, AlgRes, algRes_ext, algRes_add, lam_alg_prod
  Lean 4 core plus lang/SCBDef, lang/SCBLamProd; proofs by hand, no axioms.
-/
import lang.SCBDef
import lang.SCBLamProd

namespace SCBLamRes

open LibSemi SCBDef SCBLamHL SCBLamAll SCBLamProd

/-- a vector on {k // k < n} extended by 0. -/
def ext0 (n : Nat) (v : {k : Nat // k < n} → Int) : Nat → Int := fun k =>
  match Nat.decLt k n with
  | isTrue h => v ⟨k, h⟩
  | isFalse _ => 0

/-- the restriction of an operator on ℕ → ℤ to the first n coordinates. -/
def res (n : Nat) (f : (Nat → Int) → Nat → Int) : ({k : Nat // k < n} → Int) → {k : Nat // k < n} → Int :=
  fun v i => f (ext0 n v) i.1

section
variable (K : CSemi Int) (C : CorrData Int)

/-- F is the restriction of an operator acting like an algebraic correspondence. -/
def AlgRes (F : ({k : Nat // k < C.n} → Int) → {k : Nat // k < C.n} → Int) : Prop :=
  Exists fun f : (Nat → Int) → Nat → Int => AlgOp K C f ∧ ∀ v i, F v i = res C.n f v i

theorem algRes_ext (F G : ({k : Nat // k < C.n} → Int) → {k : Nat // k < C.n} → Int) (h : ∀ v i, F v i = G v i)
    (hF : AlgRes K C F) : AlgRes K C G := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨f, hf, fun v i => (h v i).symm.trans (e v i)⟩

/-- **sums of algebraic operators are algebraic.** -/
theorem algRes_add (hC : AlgClosed K C) (hadd : ∀ a b : Int, K.add a b = a + b)
    (F G : ({k : Nat // k < C.n} → Int) → {k : Nat // k < C.n} → Int) (hF : AlgRes K C F) (hG : AlgRes K C G) :
    AlgRes K C (addOp F G) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨g, hg, eg⟩ := hG
  refine ⟨fun v k => K.add (f v k) (g v k), algOp_add K C hC f g hf hg, fun v i => ?_⟩
  show F v i + G v i = K.add (f (ext0 C.n v) i.1) (g (ext0 C.n v) i.1)
  rw [hadd, ef v i, eg v i]
  rfl

/-- **the Lefschetz Λ of the product is algebraic when Λ1 and Λ2 are (hard Lefschetz a hypothesis).** -/
theorem lam_alg_prod (hC : AlgClosed K C) (hadd : ∀ a b : Int, K.add a b = a + b)
    (wt : {k : Nat // k < C.n} → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N)
    (L1 L2 Λ1 Λ2 H1 H2 Λ : ({k : Nat // k < C.n} → Int) → {k : Nat // k < C.n} → Int)
    (hL1 : Lin L1) (hL2 : Lin L2) (hΛ1 : Lin Λ1) (hΛ2 : Lin Λ2) (hΛ : Lin Λ)
    (hLw : ∀ e v, Hom wt e v → Hom wt (e + 2) (addOp L1 L2 v))
    (hw1 : ∀ e v, Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e v, Hom wt (e + 2) v → Hom wt e (Λ2 v))
    (hw : ∀ e v, Hom wt (e + 2) v → Hom wt e (Λ v))
    (h01 : ∀ v, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v))
    (h0 : ∀ v, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ v))
    (hc1 : ∀ v i, L1 (Λ1 v) i - Λ1 (L1 v) i = H1 v i) (hc2 : ∀ v i, L2 (Λ2 v) i - Λ2 (L2 v) i = H2 v i)
    (m1 : ∀ v i, L1 (Λ2 v) i = Λ2 (L1 v) i) (m2 : ∀ v i, L2 (Λ1 v) i = Λ1 (L2 v) i)
    (hc : ∀ v i, addOp L1 L2 (Λ v) i - Λ (addOp L1 L2 v) i = addOp H1 H2 v i)
    (inj : ∀ m k, m + k = N → ∀ v, Hom wt m v → Z (it (addOp L1 L2) k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y, Hom wt (m + k + k) y →
      Exists fun u => Hom wt m u ∧ PEq (it (addOp L1 L2) k u) y)
    (a1 : AlgRes K C Λ1) (a2 : AlgRes K C Λ2) : AlgRes K C Λ :=
  lam_prod_alg wt N hbd L1 L2 Λ1 Λ2 H1 H2 Λ hL1 hL2 hΛ1 hΛ2 hΛ hLw hw1 hw2 hw h01 h02 h0 hc1 hc2 m1 m2 hc inj surj
    (AlgRes K C) (algRes_ext K C) (algRes_add K C hC hadd Λ1 Λ2 a1 a2)

end

end SCBLamRes

#print axioms SCBLamRes.ext0
#print axioms SCBLamRes.res
#print axioms SCBLamRes.AlgRes
#print axioms SCBLamRes.algRes_ext
#print axioms SCBLamRes.algRes_add
#print axioms SCBLamRes.lam_alg_prod
