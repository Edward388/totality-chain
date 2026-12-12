/-
  lang/MonicTest — the divisibility test by a monic candidate over any commutative ring with a zero test (LGL P2d-0,
  T4, Tr23f-3g, K5b: irreducibility modulo ℓ^(N+1) by a finite search). For G = g ++ [1]:
      tstR g l = true  iff all coefficients of the remainder of l modulo G are zero (MonicDiv.divM).
  Sound: then l = q G coefficientwise (tstR_sound). Complete: if l = B G coefficientwise for some B, the test
  succeeds (tstR_complete) — the remainder ρ satisfies (B − q) G = ρ with ρ of degree < deg G, so B − q = 0 and
  ρ = 0 by lang/MonicUniq (no field needed, e.g. ℤ/ℓ^k).
    allZB, allZB_ext, allZB_of, coef_ge, tstR, tstR_sound, tstR_complete
  Lean 4 core plus lang/MonicUniq and lang/HenselDeg; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicUniq
import lang.HenselDeg

namespace MonicTest

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal add_congr)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul mk_scal ext_of_mk)

theorem and_l : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_r : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- every entry passes the zero test. -/
def allZB : List R → Bool
  | [] => true
  | x :: l => Z.isZ x && allZB l

theorem allZB_ext : ∀ l : List R, allZB K Z l = true → ∀ i, coef K l i = K.zero
  | [], _, i => by cases i <;> rfl
  | x :: l, h, i => by
    have hx : Z.isZ x = true := and_l _ _ h
    have hl : allZB K Z l = true := and_r _ _ h
    cases i with
    | zero => exact Z.sound x hx
    | succ i => exact allZB_ext l hl i

theorem allZB_of : ∀ l : List R, (∀ i, coef K l i = K.zero) → allZB K Z l = true
  | [], _ => rfl
  | x :: l, h => by
    have hx : x = K.zero := h 0
    have hl := allZB_of l (fun i => h (i + 1))
    show (Z.isZ x && allZB K Z l) = true
    rw [hx, Z.zero, hl]
    rfl

theorem coef_ge : ∀ (l : List R) (i : Nat), l.length ≤ i → coef K l i = K.zero
  | [], i, _ => by cases i <;> rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => coef_ge l i (Nat.le_of_succ_le_succ h)

/-- **the test**: the remainder modulo g ++ [1] is zero. -/
def tstR (g l : List R) : Bool := allZB K Z (MonicDiv.divM K g l).2

theorem tstR_sound (g l : List R) (h : tstR K Z g l = true) :
    Ext K l (mulR K (MonicDiv.divM K g l).1 (g ++ [K.one])) := fun i => by
  rw [MonicDiv.divM_ext K g l i, coef_add, allZB_ext K Z _ h i]
  lib_ring

theorem tstR_complete (g l B : List R) (hB : Ext K l (mulR K B (g ++ [K.one]))) : tstR K Z g l = true := by
  apply allZB_of
  have hd := MonicDiv.divM_ext K g l
  have key : Ext K (mulR K ((polRing K Z).add (mk K Z B) ((polRing K Z).neg (mk K Z (MonicDiv.divM K g l).1))).1
      (g ++ [K.one])) (MonicDiv.divM K g l).2 := by
    apply ext_of_mk K Z
    have e1 : (polRing K Z).mul (mk K Z B) (mk K Z (g ++ [K.one]))
        = (polRing K Z).add ((polRing K Z).mul (mk K Z (MonicDiv.divM K g l).1) (mk K Z (g ++ [K.one])))
          (mk K Z (MonicDiv.divM K g l).2) := by
      rw [← mk_mul, ← mk_mul, ← mk_add]
      exact mk_eq K Z _ _ (ext_trans K _ _ _ (ext_symm K _ _ hB) hd)
    rw [mk_mul, mk_val]
    calc _ = (polRing K Z).add ((polRing K Z).mul (mk K Z B) (mk K Z (g ++ [K.one])))
          ((polRing K Z).neg ((polRing K Z).mul (mk K Z (MonicDiv.divM K g l).1) (mk K Z (g ++ [K.one])))) := by
          lib_ring
      _ = _ := by rw [e1]; lib_ring
  have hlen := MonicDiv.divM_len K g l
  have hz := MonicUniq.monic_mul_zero K g _ (fun i hi => (key i).trans (coef_ge K _ i (by rw [hlen]; exact hi)))
  exact fun i => (key i).symm.trans (hz i)

end

end MonicTest

#print axioms MonicTest.and_l
#print axioms MonicTest.and_r
#print axioms MonicTest.allZB
#print axioms MonicTest.allZB_ext
#print axioms MonicTest.allZB_of
#print axioms MonicTest.coef_ge
#print axioms MonicTest.tstR
#print axioms MonicTest.tstR_sound
#print axioms MonicTest.tstR_complete
