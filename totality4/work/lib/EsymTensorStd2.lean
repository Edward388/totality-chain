/-
  lib/EsymTensorStd2.lean — T46 shared library: tensoring a root list with a two-element list [x, y]
  (pi ⊠ std of GL2 on Satake parameters).
    prod_two      A ⊗ [x, y] ~ x·A ⊕ y·A
    ln_two        ln (A ⊗ [x, y]) = ln A + ln A
    esym_two      e_k(A ⊗ [x, y]) = Σ_(i+j=k) x^i y^j e_i(A) e_j(A)
    hh_two        h_k(A ⊗ [x, y]) = Σ_(i+j=k) x^i y^j h_i(A) h_j(A)
    pf_two        local-factor coefficients of A ⊗ [x, y] in the same form
    e2_gl2x2      e_2([a, b] ⊗ [x, y]) = x y (a + b)^2 + a b (x^2 + y^2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKChar
import lib.EsymHermite
import lib.EsymApp
import lib.EsymLocalFac
import lib.EsymAltKVand

namespace LibEsymTensorStd2
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymDet LibEsymPermCG

section
variable {V : Type} (K : CRing V)

theorem prod_two (x y : V) : ∀ A : List V, List.Perm (prodList K A [x, y]) (A.map (K.mul x) ++ A.map (K.mul y))
  | [] => List.Perm.nil
  | a :: A => by
    show List.Perm (K.mul a x :: K.mul a y :: prodList K A [x, y])
      (K.mul x a :: (A.map (K.mul x) ++ K.mul y a :: A.map (K.mul y)))
    rw [show K.mul a x = K.mul x a from by lib_ring, show K.mul a y = K.mul y a from by lib_ring]
    exact List.Perm.cons _ (List.Perm.trans (List.Perm.cons _ (prod_two x y A))
      (perm_middle' (K.mul y a) (A.map (K.mul y)) (A.map (K.mul x))))

theorem ln_two (x y : V) (A : List V) : ln (prodList K A [x, y]) = ln A + ln A := by
  rw [LibEsymAltKVand.ln_perm (prod_two K x y A), ln_app, ln_map, ln_map]

/-- **e_k of A ⊗ [x, y].** -/
theorem esym_two (x y : V) (A : List V) (k : Nat) :
    esym K (prodList K A [x, y]) k
      = cv K (fun i => K.mul (LibTlatUpPow.pw K x i) (esym K A i)) (fun j => K.mul (LibTlatUpPow.pw K y j) (esym K A j)) k := by
  rw [LibSymPerm.esym_perm K (prod_two K x y A) k, LibEsymApp.esym_app]
  exact cv_ext K k _ _ _ _ (fun i => LibTlatSymScale.esym_map_scale K x A i)
    (fun j => LibTlatSymScale.esym_map_scale K y A j)

/-- **h_k of A ⊗ [x, y].** -/
theorem hh_two (x y : V) (A : List V) (k : Nat) :
    hh K (prodList K A [x, y]) k
      = cv K (fun i => K.mul (LibTlatUpPow.pw K x i) (hh K A i)) (fun j => K.mul (LibTlatUpPow.pw K y j) (hh K A j)) k := by
  rw [LibSymPerm.hh_perm K (prod_two K x y A) k, LibEsymSymPowTr.hh_app]
  exact cv_ext K k _ _ _ _ (fun i => LibEsymHermite.hh_map K x A i) (fun j => LibEsymHermite.hh_map K y A j)

/-- **Local-factor coefficients of A ⊗ [x, y].** -/
theorem pf_two (x y : V) (A : List V) (k : Nat) :
    LibEsymLocalFac.pf K (prodList K A [x, y]) k
      = K.mul (LibTlatUpPow.pw K (K.neg K.one) k)
          (cv K (fun i => K.mul (LibTlatUpPow.pw K x i) (esym K A i)) (fun j => K.mul (LibTlatUpPow.pw K y j) (esym K A j)) k) := by
  rw [LibEsymLocalFac.pf_val, esym_two]

theorem e2_gl2x2 (a b x y : V) :
    esym K (prodList K [a, b] [x, y]) 2
      = K.add (K.mul (K.mul x y) (K.mul (K.add a b) (K.add a b))) (K.mul (K.mul a b) (K.add (K.mul x x) (K.mul y y))) := by
  have h : ∀ p q r s : V, esym K [p, q, r, s] 2
      = K.add (K.add (K.add (K.add K.zero (K.mul s K.zero)) (K.mul r (K.add K.zero (K.mul s K.one))))
          (K.mul q (K.add (K.add K.zero (K.mul s K.one)) (K.mul r K.one))))
          (K.mul p (K.add (K.add (K.add K.zero (K.mul s K.one)) (K.mul r K.one)) (K.mul q K.one))) := fun _ _ _ _ => rfl
  show esym K [K.mul a x, K.mul a y, K.mul b x, K.mul b y] 2 = _
  rw [h]
  lib_ring
end

end LibEsymTensorStd2

#print axioms LibEsymTensorStd2.prod_two
#print axioms LibEsymTensorStd2.ln_two
#print axioms LibEsymTensorStd2.esym_two
#print axioms LibEsymTensorStd2.hh_two
#print axioms LibEsymTensorStd2.pf_two
#print axioms LibEsymTensorStd2.e2_gl2x2
