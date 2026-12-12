/-
  lang/KronRemQ — over a field with a zero test, a multiple of a monic G = g ++ [1] leaves remainder 0 under
  lang/MonicDiv.divM (Kronecker's factorisation over ℤ, TowerExists step T4, number-field route, step K6b-2: the
  divisibility test of a candidate factor is complete). If H·G = f coefficientwise, then f = q·G + r with r of
  length |g| gives r = (H − q)·G, and lang/PolQuot.uniq makes r = 0.
    rem_eq     mk r = (mk H − mk q)·G in the polynomial ring
    rem_zero   H·G = f (coefficientwise) ⇒ the remainder of f by G has all coefficients 0
  Lean 4 core plus lang/PolQuot; proofs by hand (lib_ring), no axioms.
-/
import lang.PolQuot
import lib.RingTac

namespace KronRemQ

open DetChain (CRing)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (PolT mk polRing ext_mk mk_eq)
open HenselDeg (mk_add mk_mul)
open ResEuclid (FieldT)
open MonicDiv (divM divM_ext divM_len)
open PolQuot (Gm)

variable {R : Type} (K : CRing R) (F : FieldT K)

theorem rem_eq (g H f : List R) (hf : Ext K (mulR K H (g ++ [K.one])) f) :
    mk K F.Z (divM K g f).2 = (polRing K F.Z).mul
      ((polRing K F.Z).add (mk K F.Z H) ((polRing K F.Z).neg (mk K F.Z (divM K g f).1))) (Gm K F g) := by
  have e1 : mk K F.Z f = (polRing K F.Z).add ((polRing K F.Z).mul (mk K F.Z (divM K g f).1) (Gm K F g))
      (mk K F.Z (divM K g f).2) := by
    rw [mk_eq K F.Z _ _ (divM_ext K g f), mk_add, mk_mul]
  have e2 : mk K F.Z f = (polRing K F.Z).mul (mk K F.Z H) (Gm K F g) := by
    rw [← mk_eq K F.Z _ _ hf, mk_mul]
  generalize mk K F.Z (divM K g f).2 = r at e1 ⊢
  generalize mk K F.Z (divM K g f).1 = q at e1 ⊢
  generalize mk K F.Z H = h at e2 ⊢
  generalize Gm K F g = G at e1 e2 ⊢
  generalize mk K F.Z f = x at e1 e2 ⊢
  generalize polRing K F.Z = P at e1 e2 ⊢
  calc r = P.add (P.add (P.mul q G) r) (P.neg (P.mul q G)) := by lib_ring
    _ = P.add x (P.neg (P.mul q G)) := by rw [← e1]
    _ = P.add (P.mul h G) (P.neg (P.mul q G)) := by rw [e2]
    _ = P.mul (P.add h (P.neg q)) G := by lib_ring

/-- **a multiple of a monic polynomial leaves remainder 0**. -/
theorem rem_zero (F : FieldT K) (g H f : List R) (hf : Ext K (mulR K H (g ++ [K.one])) f) : Ext K (divM K g f).2 [] := by
  have hz := PolQuot.uniq K F g (mk K F.Z (divM K g f).2) _
    (Nat.le_trans (PolQuot.len_trim F.Z.isZ _) (Nat.le_of_eq (divM_len K g f))) (rem_eq K F g H f hf)
  have h0 : (mk K F.Z (divM K g f).2).1 = [] := congrArg Subtype.val hz
  exact fun i => (ext_mk K F.Z (divM K g f).2 i).symm.trans (congrArg (fun l => coef K l i) h0)

end KronRemQ

#print axioms KronRemQ.rem_eq
#print axioms KronRemQ.rem_zero
