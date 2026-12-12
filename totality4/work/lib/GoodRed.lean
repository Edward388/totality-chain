/-
  lib/GoodRed.lean — T46 shared library: the formal derivative commutes with ring homomorphisms, and good
  reduction of the squarefree test.  For φ : R → L preserving +, ·, −, 0, 1 with L a field (decidable equality):
    der_map        der (φ f) = φ (der f)                       (as lists)
    res_der_map    φ(Res(f, f')) = Res(φ f, (φ f)')            (lib/ResMap)
    good_red       f monic, φ(Res(f, f')) ≠ 0 ⇒ φ f and (φ f)' are Bezout-coprime over L (lib/SqfreeTest)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMap
import lib.SqfreeTest

namespace LibGoodRed
open DetChain LibRing LibDet LibPoly LibSylvRes LibPolyDer LibResCoprime

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hadd hzero hone in
theorem castN_hom : ∀ k, φ (castN K k) = castN L k
  | 0 => hzero
  | k + 1 => by show φ (K.add K.one (castN K k)) = L.add L.one (castN L k); rw [hadd, hone, castN_hom k]

include hadd hmul hzero hone in
theorem derA_map : ∀ (p : List R) (k : Nat), derA L k (p.map φ) = (derA K k p).map φ
  | [], _ => rfl
  | a :: p, k => by
    show L.mul (castN L k) (φ a) :: derA L (k + 1) (p.map φ) = φ (K.mul (castN K k) a) :: (derA K (k + 1) p).map φ
    rw [hmul, castN_hom K L φ hadd hzero hone, derA_map p (k + 1)]

include hadd hmul hzero hone in
theorem der_map : ∀ f : List R, der L (f.map φ) = (der K f).map φ
  | [] => rfl
  | _ :: p => derA_map K L φ hadd hmul hzero hone p 1

theorem len_map : ∀ f : List R, (f.map φ).length = f.length
  | [] => rfl
  | _ :: f => congrArg Nat.succ (len_map f)

include hadd hmul hneg hzero hone in
theorem res_der_map (n m : Nat) (f : List R) :
    φ (det K (n + m) (sylv K n f (der K f))) = det L (n + m) (sylv L n (f.map φ) (der L (f.map φ))) := by
  rw [LibResMap.res_map K L φ hadd hmul hneg hzero hone, der_map K L φ hadd hmul hzero hone]

variable [DecidableEq S] (hL : NoZD L) (h10 : L.one ≠ L.zero) (inv : S → S) (hinv : ∀ a, a ≠ L.zero → L.mul a (inv a) = L.one)

include hadd hmul hneg hzero hone hL h10 hinv in
/-- **Good reduction:** φ(Res(f, f')) ≠ 0 in a field ⇒ φ f is Bezout-coprime with its derivative. -/
theorem good_red (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hne : φ (det K (m' + (m' + 1)) (sylv K m' f (der K f))) ≠ L.zero) :
    ∃ a b : List S, CEq L (addP L (mulP L a (f.map φ)) (mulP L b (der L (f.map φ)))) [L.one] := by
  refine (LibSqfreeTest.sqfree_iff L hL h10 inv hinv m' (f.map φ) ((len_map φ f).trans hf) ?_).1 ?_
  · rw [LibResMap.cf_map K L φ hzero, hm, hone]
  · rw [← res_der_map K L φ hadd hmul hneg hzero hone]; exact hne

end LibGoodRed

#print axioms LibGoodRed.castN_hom
#print axioms LibGoodRed.derA_map
#print axioms LibGoodRed.der_map
#print axioms LibGoodRed.len_map
#print axioms LibGoodRed.res_der_map
#print axioms LibGoodRed.good_red
