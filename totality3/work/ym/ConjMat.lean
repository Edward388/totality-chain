/-
  ym/ConjMat — T45, G35b-2 (step D1): a ring endomorphism φ commutes with the representation matrices:
  Mat (φ A) = φ ∘ Mat A (generic), and complex conjugation on CxRing is such an endomorphism. Lean 4 core only, no axioms.
-/
import ym.SUM2

namespace ConjMat

open DetChain LibRing LibSum Homog HomogId HomogT

variable {R : Type} (K : CRing R)

structure Hom (φ : R → R) : Prop where
  add : ∀ a b, φ (K.add a b) = K.add (φ a) (φ b)
  mul : ∀ a b, φ (K.mul a b) = K.mul (φ a) (φ b)
  one : φ K.one = K.one
  zero : φ K.zero = K.zero

def mapM (φ : R → R) (A : M2 R) : M2 R := ⟨φ A.p1, φ A.q1, φ A.p2, φ A.q2⟩

theorem hom_pw {φ : R → R} (h : Hom K φ) (a : R) : ∀ k, φ (pw K a k) = pw K (φ a) k
  | 0 => h.one
  | k + 1 => by show φ (K.mul (pw K a k) a) = K.mul (pw K (φ a) k) (φ a); rw [h.mul, hom_pw h a k]

theorem hom_castN {φ : R → R} (h : Hom K φ) : ∀ n, φ (castN K n) = castN K n
  | 0 => h.zero
  | n + 1 => by show φ (K.add K.one (castN K n)) = K.add K.one (castN K n); rw [h.add, h.one, hom_castN h n]

theorem hom_linC {φ : R → R} (h : Hom K φ) (k : Nat) (p q : R) (m : Nat) :
    φ (linC K k p q m) = linC K k (φ p) (φ q) m := by
  unfold linC; rw [h.mul, h.mul, hom_castN K h, hom_pw K h, hom_pw K h]

theorem hom_mulLin {φ : R → R} (h : Hom K φ) (c c' : Nat → R) (hc : ∀ i, φ (c i) = c' i) (p q : R) : ∀ m,
    φ (mulLin K c p q m) = mulLin K c' (φ p) (φ q) m
  | 0 => by show φ (K.mul q (c 0)) = K.mul (φ q) (c' 0); rw [h.mul, hc]
  | m + 1 => by
    show φ (K.add (K.mul p (c m)) (K.mul q (c (m + 1)))) = K.add (K.mul (φ p) (c' m)) (K.mul (φ q) (c' (m + 1)))
    rw [h.add, h.mul, h.mul, hc, hc]

theorem hom_iterLin {φ : R → R} (h : Hom K φ) (c c' : Nat → R) (hc : ∀ i, φ (c i) = c' i) (p q : R) : ∀ d m,
    φ (iterLin K c p q d m) = iterLin K c' (φ p) (φ q) d m
  | 0, m => hc m
  | d + 1, m => hom_mulLin K h _ _ (hom_iterLin h c c' hc p q d) p q m

/-- **Mat (φ A) = φ (Mat A)** -/
theorem hom_Mat {φ : R → R} (h : Hom K φ) (A : M2 R) (n m k : Nat) :
    φ (Mat K A n m k) = Mat K (mapM φ A) n m k :=
  hom_iterLin K h _ _ (fun i => hom_linC K h k _ _ i) _ _ _ _

open CxPair in
/-- complex conjugation is a ring endomorphism of CxRing -/
theorem conj_hom (K : CRing R) : Hom (CxRing.ring K) (cconj K) where
  add := fun a b => by show cconj K (cadd K a b) = cadd K (cconj K a) (cconj K b); dsimp only [cconj, cadd]; congr 1; lib_ring
  mul := fun a b => conj_mul K a b
  one := by show ((K.one, K.neg K.zero) : Cx R) = (K.one, K.zero); congr 1; lib_ring
  zero := by show ((K.zero, K.neg K.zero) : Cx R) = (K.zero, K.zero); congr 1; lib_ring

end ConjMat

#print axioms ConjMat.hom_iterLin
#print axioms ConjMat.hom_Mat
#print axioms ConjMat.conj_hom
