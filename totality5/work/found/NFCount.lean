/-
  T106 (b), slice N4c(i). found/NFCount — in the classical point, over a
  parameter value P with a copy of ℕ in μ: the small subsets of μ inject
  into μ (μ^{<κ} = μ, the counting fact behind the f-maps of con-nf), with
  injectivity up to pointwise equivalence (no function extensionality):
  * each segment {x | x < m} has its power set coded into μ (strong limit);
  * a small set is bounded (cof μ ≥ κ); its code is the pair (bound, code of
    its trace on the segment below the bound), paired by Hessenberg;
  * small sets of atoms (μ × κ) are coded into μ as well.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFStruct
import found.Hessenberg

namespace Found

namespace NFC

open CP WO Card NFP NFPO NFB NFS

variable (K : Classical') (P : ParamsO)

/-- a small subset of a type A -/
structure SSet (A : Type) where
  S : A → Prop
  small : Small P {x // S x}

/-- the power set of each segment of μ is coded into μ, injectively up to ↔ -/
theorem seg_code (m : P.μ) :
    ∃ g : ({x // P.ltμ x m} → Prop) → P.μ, ∀ S T, g S = g T → ∀ x, S x ↔ T x :=
  match P.μ_strong m with
  | ⟨_, ⟨f, hf⟩, ⟨⟨h, hh⟩, _⟩⟩ => ⟨fun S => h (fun b => ∃ x, f x = b ∧ S x), fun S T eq x => by
      have e2 := congrFun (hh _ _ eq) (f x)
      constructor
      · intro hs
        have w : ∃ y, f y = f x ∧ T y := e2 ▸ ⟨x, rfl, hs⟩
        match w with
        | ⟨y, hy, ht⟩ => exact (hf _ _ hy) ▸ ht
      · intro ht
        have w : ∃ y, f y = f x ∧ S y := e2.symm ▸ ⟨x, rfl, ht⟩
        match w with
        | ⟨y, hy, hs⟩ => exact (hf _ _ hy) ▸ hs⟩

def SegCode (m : P.μ) (g : ({x // P.ltμ x m} → Prop) → P.μ) : Prop := ∀ S T, g S = g T → ∀ x, S x ↔ T x

def G (m : P.μ) : ({x // P.ltμ x m} → Prop) → P.μ := K.ch (SegCode P m) (seg_code P m)

theorem G_spec (m : P.μ) : SegCode P m (G K P m) := K.ch_spec (SegCode P m) (seg_code P m)

def bound (A : SSet P P.μ) : P.μ := K.ch (fun b => ∀ x, A.S x → P.ltμ x b) (P.μ_cof A.S A.small)

theorem bound_spec (A : SSet P P.μ) : ∀ x, A.S x → P.ltμ x (bound K P A) :=
  K.ch_spec (fun b => ∀ x, A.S x → P.ltμ x b) (P.μ_cof A.S A.small)

variable {e : Nat → P.μ} (he : Inj e)

def pair : P.μ × P.μ → P.μ := K.ch (fun F : P.μ × P.μ → P.μ => Inj F) (Hess.hessenberg K he)

theorem pair_inj : Inj (pair K P he) := K.ch_spec (fun F : P.μ × P.μ → P.μ => Inj F) (Hess.hessenberg K he)

/-- the code of a small subset of μ -/
def code (A : SSet P P.μ) : P.μ :=
  pair K P he (bound K P A, G K P (bound K P A) (fun x => A.S x.val))

theorem code_aux (A B : SSet P P.μ) : ∀ a b, a = b → (∀ x, A.S x → P.ltμ x a) → (∀ x, B.S x → P.ltμ x b) →
    G K P a (fun x => A.S x.val) = G K P b (fun x => B.S x.val) → ∀ x, A.S x ↔ B.S x := by
  intro a b hab ha hb eg x
  subst hab
  have sp := G_spec K P a _ _ eg
  exact ⟨fun hx => (sp ⟨x, ha x hx⟩).1 hx, fun hx => (sp ⟨x, hb x hx⟩).2 hx⟩

/-- small subsets of μ inject into μ, up to pointwise equivalence -/
theorem code_inj (A B : SSet P P.μ) (h : code K P he A = code K P he B) : ∀ x, A.S x ↔ B.S x := by
  have hp := pair_inj K P he _ _ h
  exact code_aux K P A B _ _ (congrArg Prod.fst hp) (bound_spec K P A) (bound_spec K P B) (congrArg Prod.snd hp)

/-! ## small sets of atoms -/

/-- an injection of atoms μ × κ into μ -/
def atomCode : Atom P → P.μ := fun a =>
  pair K P he (a.1, K.ch (fun f : P.κ → P.μ => Inj f) P.κ_lt_μ.1 a.2)

theorem atomCode_inj : Inj (atomCode K P he) := fun a b h => by
  have hp : (a.1, K.ch (fun f : P.κ → P.μ => Inj f) P.κ_lt_μ.1 a.2) =
      (b.1, K.ch (fun f : P.κ → P.μ => Inj f) P.κ_lt_μ.1 b.2) := pair_inj K P he _ _ h
  have h1' := congrArg Prod.fst hp
  have h1 : a.1 = b.1 := h1'
  have h2' := congrArg Prod.snd hp
  have h2 : a.2 = b.2 := K.ch_spec (fun f : P.κ → P.μ => Inj f) P.κ_lt_μ.1 _ _ h2'
  match a, b, h1, h2 with
  | (_, _), (_, _), h1, h2 => exact Prod.ext h1 h2

/-- the image of a small set of atoms is a small subset of μ -/
def imgSet (A : SSet P (Atom P)) : SSet P P.μ where
  S y := ∃ a, atomCode K P he a = y ∧ A.S a
  small := small_of_inj P (fun y => (⟨K.ch (fun a => atomCode K P he a = y.val ∧ A.S a) y.property,
      (K.ch_spec (fun a => atomCode K P he a = y.val ∧ A.S a) y.property).2⟩ : {a // A.S a}))
    (fun y z e => Subtype.ext (by
      have hy := (K.ch_spec (fun a => atomCode K P he a = y.val ∧ A.S a) y.property).1
      have hz := (K.ch_spec (fun a => atomCode K P he a = z.val ∧ A.S a) z.property).1
      have e' := congrArg Subtype.val e
      have e'' : K.ch (fun a => atomCode K P he a = y.val ∧ A.S a) y.property =
          K.ch (fun a => atomCode K P he a = z.val ∧ A.S a) z.property := e'
      rw [e''] at hy
      exact hy.symm.trans hz)) A.small

def codeA (A : SSet P (Atom P)) : P.μ := code K P he (imgSet K P he A)

/-- small sets of atoms inject into μ, up to pointwise equivalence -/
theorem codeA_inj (A B : SSet P (Atom P)) (h : codeA K P he A = codeA K P he B) : ∀ a, A.S a ↔ B.S a := by
  have c := code_inj K P he _ _ h
  intro a
  constructor
  · intro ha
    match (c (atomCode K P he a)).1 ⟨a, rfl, ha⟩ with
    | ⟨b, hb, hb'⟩ => exact (atomCode_inj K P he _ _ hb) ▸ hb'
  · intro ha
    match (c (atomCode K P he a)).2 ⟨a, rfl, ha⟩ with
    | ⟨b, hb, hb'⟩ => exact (atomCode_inj K P he _ _ hb) ▸ hb'

end NFC

end Found

#print axioms Found.NFC.seg_code
#print axioms Found.NFC.G_spec
#print axioms Found.NFC.bound_spec
#print axioms Found.NFC.pair_inj
#print axioms Found.NFC.code_inj
#print axioms Found.NFC.atomCode_inj
#print axioms Found.NFC.imgSet
#print axioms Found.NFC.codeA_inj
#print axioms Found.NFC.code_aux
