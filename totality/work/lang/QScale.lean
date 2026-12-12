/-
  lang/QScale — clearing denominators of a monic rational polynomial by the substitution x ↦ x/c (LGL P2d-0, T4,
  Tr20a). Over a commutative ring, composition with [0, s] multiplies the i-th coefficient by s^i (coef_compS); for
  c s = 1 the compositions with [0, c] and [0, s] are inverse ring maps of polRing, so they keep irreducibility
  (irr_comp) and units (unit_back). Over ℚ with c = a + 1 a common denominator of l (c l integral):
      F = c^n · l(x/c) has integer coefficients and is monic of degree n.                      (scale_int)
    coef_compS, pw_add, pw_one, pw_inv, comp_x, cm_inv, unit_back, irr_comp, cs_one, castQ_pw, alg1, int_list,
    scale_int
  Lean 4 core plus lang/GaussIrr, lang/ShiftIrr and lib/PolyComp; proofs by hand (lib_ring, lib_nat, lib_int),
  no axioms.
-/
import lang.GaussIrr
import lang.ZIrrFac
import lang.ShiftIrr

namespace QScale

open DetChain
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (addP mulP)
open LibPolyComp (compP)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR coef_scal coef_add cons_congr)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq)
open HenselDeg (mul_single_ext)
open Frobenius (pw)
open KronCast (castQ castQ_inj castQ_mul)
open KronDivZ (castH)
open MonicD (MonicD)
open FactorRoot (coef_mapH)
open ShiftIrr (Cm cm_congr cm_mul cm_one)
open GaussDesc (IntL)

section Gen
variable {R : Type} (K : CRing R)

/-- **the coefficients of p(s x).** -/
theorem coef_compS (s : R) : ∀ (p : List R) (i : Nat),
    coef K (compP K [K.zero, s] p) i = K.mul (pw K s i) (coef K p i)
  | [], i => by
    show K.zero = K.mul (pw K s i) K.zero
    lib_ring
  | c :: p, i => by
    show coef K (addP K [c] (mulP K [K.zero, s] (compP K [K.zero, s] p))) i = _
    rw [SplitLast.addP_eq, SplitLast.mulP_eq, coef_add]
    have e1 : Ext K (mulR K [K.zero, s] (compP K [K.zero, s] p)) (K.zero :: scal K s (compP K [K.zero, s] p)) :=
      ext_trans K _ _ _ (Found.Mot59.shift_mul K [s] _) (cons_congr K _ _ _ _ rfl (mul_single_ext K s _))
    rw [e1 i]
    cases i with
    | zero =>
      show K.add c K.zero = K.mul K.one c
      lib_ring
    | succ j =>
      show K.add K.zero (coef K (scal K s (compP K [K.zero, s] p)) j) = K.mul (K.mul (pw K s j) s) (coef K p j)
      rw [coef_scal, coef_compS s p j]
      lib_ring

theorem pw_add (x : R) (i : Nat) : ∀ j, pw K x (i + j) = K.mul (pw K x i) (pw K x j)
  | 0 => by
    show pw K x i = K.mul (pw K x i) K.one
    lib_ring
  | j + 1 => by
    show K.mul (pw K x (i + j)) x = K.mul (pw K x i) (K.mul (pw K x j) x)
    rw [pw_add x i j]
    lib_ring

theorem pw_one : ∀ i, pw K K.one i = K.one
  | 0 => rfl
  | j + 1 => by
    show K.mul (pw K K.one j) K.one = K.one
    rw [pw_one j]
    lib_ring

theorem pw_inv (c s : R) (h : K.mul c s = K.one) (i : Nat) : K.mul (pw K c i) (pw K s i) = K.one := by
  rw [← Frobenius.pw_mul, h, pw_one]

/-- **[0, c] ∘ [0, s] = x when c s = 1.** -/
theorem comp_x (Z : ZTest K) (c s : R) (h : K.mul c s = K.one) :
    mk K Z (compP K [K.zero, c] [K.zero, s]) = mk K Z [K.zero, K.one] :=
  mk_eq K Z _ _ (fun i => match i with
    | 0 => by
      rw [coef_compS]
      show K.mul K.one K.zero = K.zero
      lib_ring
    | 1 => by
      rw [coef_compS]
      show K.mul (K.mul K.one c) s = K.one
      have e : K.mul (K.mul K.one c) s = K.mul c s := by lib_ring
      rw [e]
      exact h
    | j + 2 => by
      rw [coef_compS]
      show K.mul (pw K c (j + 2)) K.zero = K.zero
      lib_ring)

theorem cm_inv (Z : ZTest K) (q r : List R) (hrq : mk K Z (compP K r q) = mk K Z [K.zero, K.one]) (P : PolT K Z) :
    Cm K Z r (Cm K Z q P) = P :=
  (cm_congr K Z r (compP K q P.1)).trans ((CompHom.comp_inv K Z r q hrq P.1).trans (mk_val K Z P))

/-- **units come back along an invertible composition.** -/
theorem unit_back (Z : ZTest K) (q r : List R) (hqr : mk K Z (compP K q r) = mk K Z [K.zero, K.one])
    (x : PolT K Z)
    (hx : LibIrrDomain.Unit' (polRing K Z) (Cm K Z r x)) : LibIrrDomain.Unit' (polRing K Z) x := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨Cm K Z q w, ?_⟩
  have e2 := congrArg (Cm K Z q) hw
  rw [cm_mul, cm_inv K Z r q hqr, cm_one] at e2
  exact e2

/-- **an invertible composition keeps irreducibility.** -/
theorem irr_comp (Z : ZTest K) (q r : List R) (hqr : mk K Z (compP K q r) = mk K Z [K.zero, K.one])
    (hrq : mk K Z (compP K r q) = mk K Z [K.zero, K.one]) (D : PolT K Z)
    (hD : LibIrrDomain.Irr (polRing K Z) D) : LibIrrDomain.Irr (polRing K Z) (Cm K Z q D) := fun a b hab => by
  have e : D = (polRing K Z).mul (Cm K Z r a) (Cm K Z r b) := by
    rw [← cm_mul, ← hab, cm_inv K Z q r hrq]
  cases hD _ _ e with
  | inl ha => exact Or.inl (unit_back K Z q r hqr a ha)
  | inr hb => exact Or.inr (unit_back K Z q r hqr b hb)

theorem alg1 (A B C D E : R) (h : K.mul A B = K.one) :
    K.mul (K.mul A (K.mul C D)) (K.mul B E) = K.mul C (K.mul D E) := by
  have e : K.mul (K.mul A (K.mul C D)) (K.mul B E) = K.mul (K.mul A B) (K.mul C (K.mul D E)) := by lib_ring
  rw [e, h]
  lib_ring

end Gen

/-- **(a + 1) · 1/(a + 1) = 1.** -/
theorem cs_one (a : Nat) : ratR.mul (castQ (Int.ofNat (a + 1))) (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) = ratR.one := by
  show LibRat.mulQ (LibRat.normQ (Int.ofNat (a + 1)) 1 (Nat.succ_pos 0)) (LibRat.normQ 1 (a + 1) (Nat.succ_pos a))
    = LibRat.normQ 1 1 (Nat.succ_pos 0)
  rw [LibRat.mul_nn]
  apply (LibRat.normQ_eq_iff _ _ _ _ _ _).2
  rw [LibRat.ofNat_mul_split]
  lib_int

theorem castQ_pw (z : Int) : ∀ r, pw ratR (castQ z) r = castQ (pw intR z r)
  | 0 => rfl
  | r + 1 => by
    show ratR.mul (pw ratR (castQ z) r) (castQ z) = castQ (intR.mul (pw intR z r) z)
    rw [castQ_pw z r]
    exact (castQ_mul (pw intR z r) z).symm

/-- a rational list with integral coefficients is the image of an integer list. -/
theorem int_list : ∀ g : List Q, (∀ i, Exists fun z : Int => coef ratR g i = castQ z) →
    Exists fun G : List Int => Ext ratR (G.map castH.f) g
  | [], _ => ⟨[], fun _ => rfl⟩
  | q :: g, h => by
    obtain ⟨z, hz⟩ := h 0
    obtain ⟨G, hG⟩ := int_list g (fun i => h (i + 1))
    exact ⟨z :: G, cons_congr ratR _ _ _ _ hz.symm hG⟩

/-- **c^n l(x/c) is a monic integer polynomial.** -/
theorem scale_int (l : List Q) (e : Nat) (hl : MonicD ratR l (e + 1)) (a : Nat) (L : List Int)
    (hL : IntL (a + 1) l L) :
    Exists fun F : List Int => MonicD intR F (e + 1) ∧
      Ext ratR (F.map castH.f) (scal ratR (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
        (compP ratR [ratR.zero, LibRat.normQ 1 (a + 1) (Nat.succ_pos a)] l)) := by
  have hcs := cs_one a
  have hco : ∀ i, coef ratR (scal ratR (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
      (compP ratR [ratR.zero, LibRat.normQ 1 (a + 1) (Nat.succ_pos a)] l)) i
      = ratR.mul (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
        (ratR.mul (pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) i) (coef ratR l i)) := fun i => by
    rw [coef_scal, coef_compS]
  have hLi : ∀ i, castQ (coef intR L i) = ratR.mul (castQ (Int.ofNat (a + 1))) (coef ratR l i) := fun i => by
    have h := hL i
    rw [coef_mapH intR ratR castH L i, coef_scal] at h
    exact h
  have hm : MonicD ratR (scal ratR (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
      (compP ratR [ratR.zero, LibRat.normQ 1 (a + 1) (Nat.succ_pos a)] l)) (e + 1) := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hco, hl.1]
      have e4 : ratR.mul (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
          (ratR.mul (pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1)) ratR.one)
          = ratR.mul (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
            (pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1)) := by lib_ring
      rw [e4]
      exact pw_inv ratR _ _ hcs (e + 1)
    · rw [hco, hl.2 i hi]
      lib_ring
  have hz : ∀ i, Exists fun z : Int => coef ratR (scal ratR (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1))
      (compP ratR [ratR.zero, LibRat.normQ 1 (a + 1) (Nat.succ_pos a)] l)) i = castQ z := fun i =>
    match Nat.lt_or_ge i (e + 1) with
    | Or.inl hlt => by
      obtain ⟨r, hr⟩ := ZIrrFac.le_dest hlt
      refine ⟨pw intR (Int.ofNat (a + 1)) r * coef intR L i, ?_⟩
      have h1 : pw ratR (castQ (Int.ofNat (a + 1))) (e + 1)
          = ratR.mul (pw ratR (castQ (Int.ofNat (a + 1))) i)
            (ratR.mul (pw ratR (castQ (Int.ofNat (a + 1))) r) (castQ (Int.ofNat (a + 1)))) := by
        have en : e + 1 = i + (r + 1) := hr.trans (by lib_nat)
        rw [en]
        exact pw_add ratR _ i (r + 1)
      rw [hco, h1, castQ_mul, ← castQ_pw, hLi]
      exact alg1 ratR _ _ _ _ _ (pw_inv ratR _ _ hcs i)
    | Or.inr hge =>
      match Nat.lt_or_ge (e + 1) i with
      | Or.inl hlt => ⟨0, (hm.2 i hlt).trans KronCast.castQ_zero.symm⟩
      | Or.inr hge2 => by
        have ei : i = e + 1 := Nat.le_antisymm hge2 hge
        refine ⟨1, ?_⟩
        rw [ei]
        exact hm.1
  obtain ⟨F, hF⟩ := int_list _ hz
  exact ⟨F, GaussIrr.monic_int _ F (e + 1) hm hF, hF⟩

end QScale

#print axioms QScale.coef_compS
#print axioms QScale.pw_add
#print axioms QScale.pw_one
#print axioms QScale.pw_inv
#print axioms QScale.comp_x
#print axioms QScale.cm_inv
#print axioms QScale.unit_back
#print axioms QScale.irr_comp
#print axioms QScale.alg1
#print axioms QScale.cs_one
#print axioms QScale.castQ_pw
#print axioms QScale.int_list
#print axioms QScale.scale_int
