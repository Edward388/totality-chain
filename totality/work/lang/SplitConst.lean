/-
  lang/SplitConst — a monic polynomial with as many approximate roots as its degree is their product up to D^k
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). Over a commutative
  ring, the product Π_(t ∈ T) (x − t) has top coefficient 1 at index |T| (lprod_top); a cofactor of length at most
  one multiplies coefficientwise as a constant (coef_mul_short). If G has length |T| + 1 and top coefficient 1, and
  the entries of T are approximate roots of G up to m, pairwise distinct up to D, then lang/HSplitD.splitL_all
  leaves a constant cofactor q, the top coefficients give q = D^k − m E_|T|, and so coefficientwise
      D^k · G_i = D^k · (Π_(t ∈ T) (x − t))_i + m · E′_i,     k = tri |T|                          (split_const)
    coef_padd, coef_pmul, coef_mul_short, one_add, lprod_top, split_const
  Lean 4 core plus lang/HSplitD, lang/PolyTop, found/Mot59; proofs by hand (lib_ring), no axioms.
-/
import lang.HSplitD
import lang.PolyTop
import found.Mot59
import lib.RingTac

namespace SplitConst

open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot58 (mulR addR scal coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open HSplitB (lin cst lprod)
open HSplitC (AllPair AllRoot)
open HSplitD (tri)
open PolyTop (TopAt)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem coef_padd (X Y : PolT K Z) (i : Nat) :
    coef K ((polRing K Z).add X Y).1 i = K.add (coef K X.1 i) (coef K Y.1 i) := by
  show coef K (mk K Z (addR K X.1 Y.1)).1 i = _
  rw [ext_mk K Z _ i, coef_add]

theorem coef_pmul (X Y : PolT K Z) (i : Nat) :
    coef K ((polRing K Z).mul X Y).1 i = coef K (mulR K X.1 Y.1) i :=
  ext_mk K Z _ i

/-- **a factor of length at most one acts as a constant.** -/
theorem coef_mul_short (P : List R) : ∀ Q : List R, Q.length ≤ 1 → ∀ i : Nat,
    coef K (mulR K P Q) i = K.mul (coef K P i) (coef K Q 0)
  | [], _, i => by
    rw [Found.Mot59.mul_comm' K P [] i]
    show K.zero = K.mul (coef K P i) K.zero
    lib_ring
  | [q0], _, i => by
    rw [Found.Mot59.mul_comm' K P [q0] i]
    show coef K (addR K (scal K q0 P) [K.zero]) i = K.mul (coef K P i) q0
    rw [coef_add, coef_scal]
    cases i with
    | zero =>
      show K.add (K.mul q0 (coef K P 0)) K.zero = K.mul (coef K P 0) q0
      lib_ring
    | succ i =>
      show K.add (K.mul q0 (coef K P (i + 1))) K.zero = K.mul (coef K P (i + 1)) q0
      lib_ring
  | _ :: _ :: Q, h, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

theorem one_add : ∀ n : Nat, 1 + n = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_add n)

/-- **Π_(t ∈ T) (x − t) is monic of degree |T|.** -/
theorem lprod_top : ∀ T : List R, TopAt K (lprod K Z T).1 T.length K.one
  | [] => PolyTop.top_ext K [K.one] _ (fun i => (ext_mk K Z [K.one] i).symm) 0 K.one ⟨rfl, fun _ => rfl⟩
  | t :: L => by
    have hlin : TopAt K (lin K Z t).1 1 K.one :=
      PolyTop.top_ext K [K.neg t, K.one] _ (fun i => (ext_mk K Z [K.neg t, K.one] i).symm) 1 K.one ⟨rfl, fun _ => rfl⟩
    have h := PolyTop.top_mul K (lprod K Z L).1 L.length K.one (lprod_top L) (lin K Z t).1 1 K.one hlin
    rw [one_add L.length] at h
    have h2 := PolyTop.top_ext K _ (mk K Z (mulR K (lin K Z t).1 (lprod K Z L).1)).1
      (fun i => (ext_mk K Z _ i).symm) (L.length + 1) _ h
    show TopAt K (mk K Z (mulR K (lin K Z t).1 (lprod K Z L).1)).1 (L.length + 1) K.one
    refine ⟨?_, h2.2⟩
    rw [h2.1]
    lib_ring

/-- **a monic G with |T| = deg G approximate roots, pairwise distinct up to D, is their product up to D^k mod m.** -/
theorem split_const (m D : R) (G T : List R) (hp : AllPair K m D T) (hr : AllRoot K m G T)
    (hG : G.length = T.length + 1) (htop : coef K G T.length = K.one) :
    Exists fun E' : List R => ∀ i : Nat, K.mul (pw K D (tri T.length)) (coef K G i)
      = K.add (K.mul (pw K D (tri T.length)) (coef K (lprod K Z T).1 i)) (K.mul m (coef K E' i)) := by
  obtain ⟨Q, E, hQl, hQ⟩ := HSplitD.splitL_all K Z m D G T 1 hp hr hG.symm
  have hc : ∀ i, K.mul (pw K D (tri T.length)) (coef K G i)
      = K.add (K.mul (coef K (lprod K Z T).1 i) (coef K Q.1 0)) (K.mul m (coef K E.1 i)) := fun i => by
    have e' : coef K ((polRing K Z).mul (cst K Z (pw K D (tri T.length))) (mk K Z G)).1 i
        = coef K ((polRing K Z).add ((polRing K Z).mul (lprod K Z T) Q) ((polRing K Z).mul (cst K Z m) E)).1 i :=
      congrArg (fun X => coef K X.1 i) hQ
    rw [HSplitD.coef_cmul K Z, ext_mk K Z G i, coef_padd K Z, coef_pmul K Z,
      coef_mul_short K (lprod K Z T).1 Q.1 hQl i, HSplitD.coef_cmul K Z] at e'
    exact e'
  have hr0 := hc T.length
  rw [htop, (lprod_top K Z T).1] at hr0
  have hq0 : coef K Q.1 0 = K.add (K.mul (pw K D (tri T.length)) K.one) (K.neg (K.mul m (coef K E.1 T.length))) := by
    rw [hr0]
    lib_ring
  refine ⟨addR K E.1 (scal K (K.neg (coef K E.1 T.length)) (lprod K Z T).1), fun i => ?_⟩
  rw [coef_add, coef_scal, hc i, hq0]
  lib_ring

end

end SplitConst

#print axioms SplitConst.coef_padd
#print axioms SplitConst.coef_pmul
#print axioms SplitConst.coef_mul_short
#print axioms SplitConst.one_add
#print axioms SplitConst.lprod_top
#print axioms SplitConst.split_const
