/-
  lang/MonicD — monic of exact degree, coefficientwise (LGL P2d-0, T4, the degree of the norm). MonicD p e says
  coef p e = 1 and coef p i = 0 for i > e. Over any commutative ring:
      MonicD p e, MonicD q f ⇒ MonicD (p q) (e + f),     MonicD q e ⇒ MonicD ((x − r) q) (e + 1),
      MonicD p e ⇒ p = firstN p e ++ [1] coefficientwise, |firstN p e| = e,                    (monic_split)
  and a product of t polynomials (in polRing) each monic of degree d is monic of degree dsum d t = d + … + d.
    MonicD, monic_ext, one_monic, succ_add', mul_monic, lin_monic, firstN, coef_tail, monic_split, len_firstN, dsum,
    prod_monic
  Lean 4 core plus lang/LinFacM and lang/NormProd; proofs by hand (lib_ring), no axioms.
-/
import lang.LinFacM
import lang.NormProd

namespace MonicD

open DetChain
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_congr_l)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open LinFacM (lin)
open NormProd (prodT)

variable {R : Type} (K : CRing R)

/-- monic of exact degree e. -/
def MonicD (p : List R) (e : Nat) : Prop := coef K p e = K.one ∧ ∀ i, e < i → coef K p i = K.zero

theorem monic_ext (p q : List R) (e : Nat) (h : Ext K p q) (hp : MonicD K p e) : MonicD K q e :=
  ⟨(h e).symm.trans hp.1, fun i hi => (h i).symm.trans (hp.2 i hi)⟩

theorem one_monic : MonicD K [K.one] 0 := ⟨rfl, fun i hi => by
  cases i with
  | zero => exact absurd hi (Nat.lt_irrefl 0)
  | succ _ => rfl⟩

theorem succ_add' (e f : Nat) : e + 1 + f = e + f + 1 := Nat.succ_add e f

/-- **products of monic polynomials.** -/
theorem mul_monic (q : List R) (f : Nat) (hq : MonicD K q f) : ∀ (e : Nat) (p : List R), MonicD K p e →
    MonicD K (mulR K p q) (e + f)
  | 0, p, hp => by
    have hp1 : Ext K p [K.one] := fun i => by
      cases i with
      | zero => exact hp.1
      | succ j => exact (hp.2 (j + 1) (Nat.zero_lt_succ j)).trans rfl
    have e1 : Ext K (mulR K [K.one] q) q := fun i => by
      show coef K (addR K (scal K K.one q) [K.zero]) i = coef K q i
      rw [coef_add, coef_scal, K.one_mul]
      cases i with
      | zero =>
        show K.add (coef K q 0) K.zero = coef K q 0
        rw [K.add_comm, K.zero_add]
      | succ j =>
        show K.add (coef K q (j + 1)) K.zero = coef K q (j + 1)
        rw [K.add_comm, K.zero_add]
    rw [Nat.zero_add]
    exact monic_ext K _ _ f (ext_symm K _ _ (ext_trans K _ _ _ (mul_congr_l K q p _ hp1) e1)) hq
  | e + 1, [], hp => by
    have h10 : K.zero = K.one := hp.1
    refine ⟨h10, fun _ _ => rfl⟩
  | e + 1, a :: p, hp => by
    have ih := mul_monic q f hq e p ⟨hp.1, fun i hi => hp.2 (i + 1) (Nat.succ_lt_succ hi)⟩
    rw [succ_add']
    refine ⟨?_, fun i hi => ?_⟩
    · show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) (e + f + 1) = K.one
      rw [coef_add, coef_scal, hq.2 (e + f + 1) (Nat.lt_succ_of_le (Nat.le_add_left f e)), mul_zero K, K.zero_add]
      exact ih.1
    · show coef K (addR K (scal K a q) (K.zero :: mulR K p q)) i = K.zero
      rw [coef_add, coef_scal, hq.2 i (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left f e) (Nat.le_succ _)) hi),
        mul_zero K, K.zero_add]
      cases i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hi)

/-- **(x − r) q is monic of degree e + 1.** -/
theorem lin_monic (r : R) (q : List R) (e : Nat) (hq : MonicD K q e) : MonicD K (lin K r q) (e + 1) := by
  refine ⟨?_, fun i hi => ?_⟩
  · show coef K (addR K (K.zero :: q) (scal K (K.neg r) q)) (e + 1) = K.one
    rw [coef_add, coef_scal, hq.2 (e + 1) (Nat.lt_succ_self e), mul_zero K]
    show K.add (coef K q e) K.zero = K.one
    rw [hq.1, K.add_comm, K.zero_add]
  · show coef K (addR K (K.zero :: q) (scal K (K.neg r) q)) i = K.zero
    rw [coef_add, coef_scal, hq.2 i (Nat.lt_trans (Nat.lt_succ_self e) hi), mul_zero K]
    cases i with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ j =>
      show K.add (coef K q j) K.zero = K.zero
      rw [hq.2 j (Nat.lt_of_succ_lt_succ hi), K.add_comm, K.zero_add]

/-- the coefficients 0, …, e − 1. -/
def firstN : List R → Nat → List R
  | _, 0 => []
  | p, e + 1 => coef K p 0 :: firstN p.tail e

theorem coef_tail : ∀ (p : List R) (i : Nat), coef K p.tail i = coef K p (i + 1)
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem len_firstN : ∀ (e : Nat) (p : List R), (firstN K p e).length = e
  | 0, _ => rfl
  | e + 1, p => congrArg Nat.succ (len_firstN e p.tail)

/-- **a monic polynomial is its lower coefficients followed by 1.** -/
theorem monic_split : ∀ (e : Nat) (p : List R), MonicD K p e → Ext K p (firstN K p e ++ [K.one])
  | 0, p, hp => fun i => by
    cases i with
    | zero => exact hp.1
    | succ j => exact hp.2 (j + 1) (Nat.zero_lt_succ j)
  | e + 1, p, hp => fun i => by
    cases i with
    | zero => rfl
    | succ j =>
      have ih := monic_split e p.tail ⟨(coef_tail K p e).trans hp.1,
        fun i hi => (coef_tail K p i).trans (hp.2 (i + 1) (Nat.succ_lt_succ hi))⟩
      show coef K p (j + 1) = coef K (firstN K p.tail e ++ [K.one]) j
      rw [← coef_tail K p j]
      exact ih j

/-- d + d + … + d (t times). -/
def dsum (d : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => d + dsum d t

/-- **a product of t monic polynomials of degree d is monic of degree dsum d t.** -/
theorem prod_monic (Z : ZTest K) (d : Nat) : ∀ (t : Nat) (X : Nat → PolT K Z), (∀ k, k < t → MonicD K (X k).1 d) →
    MonicD K (prodT (polRing K Z) t X).1 (dsum d t)
  | 0, _, _ => monic_ext K _ _ 0 (ext_symm K _ _ (ext_mk K Z [K.one])) (one_monic K)
  | t + 1, X, hX => by
    have ih := prod_monic Z d t (fun k => X (k + 1)) (fun k hk => hX (k + 1) (Nat.succ_lt_succ hk))
    show MonicD K (mk K Z (mulR K (X 0).1 (prodT (polRing K Z) t (fun k => X (k + 1))).1)).1 (d + dsum d t)
    exact monic_ext K _ _ _ (ext_symm K _ _ (ext_mk K Z _)) (mul_monic K _ _ ih d (X 0).1 (hX 0 (Nat.zero_lt_succ t)))

end MonicD

#print axioms MonicD.monic_ext
#print axioms MonicD.one_monic
#print axioms MonicD.succ_add'
#print axioms MonicD.mul_monic
#print axioms MonicD.lin_monic
#print axioms MonicD.firstN
#print axioms MonicD.coef_tail
#print axioms MonicD.len_firstN
#print axioms MonicD.monic_split
#print axioms MonicD.dsum
#print axioms MonicD.prod_monic
