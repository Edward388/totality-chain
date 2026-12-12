/-
  lib/QuadNormSurj.lean — T46 shared library: every element of F_p is a norm from F_p[√n]
  (R = F_p: every element fixed by the Frobenius, no zero divisors, 1 ≠ 0; p = 2m + 1, m > 0, n^m = −1).
  The m + 1 values a² and the m + 1 values c + n b² (a, b ∈ {0, …, m}) are each distinct, and 2m + 2 > p:
    nonres_ne_zero   n ≠ 0
    norm_surj        ∀ c, ∃ a b, a² − n b² = c
    quad_nrm_surj    ∀ c, ∃ a b, N_2(a, b) = emb c in F_p[√n]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqList

namespace LibQuadNormSurj
open DetChain LibRing LibPoly LibQuadRing LibSqList

variable {R : Type} [DecidableEq R] (K : CRing R) (n : R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
theorem nonres_ne_zero (h10 : K.one ≠ K.zero) (m : Nat) (hm : 0 < m) (hn : pw K n m = K.neg K.one) : n ≠ K.zero := by
  intro h0
  match m, hm with
  | m' + 1, _ =>
    rw [h0, LibFrobCastZ.pw_zero_succ K m'] at hn
    apply h10
    calc K.one = K.neg (K.neg K.one) := by lib_ring
      _ = K.zero := by rw [← hn]; lib_ring

include hp hc in
/-- **Every element of F_p is a² − n b².** -/
theorem norm_surj (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (c : R) :
    ∃ a b : R, qnorm K n (a, b) = c := by
  let fA : R → R := fun x => K.mul x x
  let fB : R → R := fun x => K.add c (K.mul n (K.mul x x))
  match cross (lstF K fA m) (lstF K fB m) with
  | Or.inl ⟨y, hyB, hyA⟩ =>
    match mem_lstF K fB y m hyB, mem_lstF K fA y m hyA with
    | ⟨j, _, ej⟩, ⟨i, _, ei⟩ =>
      refine ⟨castN K i, castN K j, ?_⟩
      have e : K.mul (castN K i) (castN K i) = K.add c (K.mul n (K.mul (castN K j) (castN K j))) := ei.symm.trans ej
      show K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul n (K.mul (castN K j) (castN K j)))) = c
      rw [e]; generalize K.mul n (K.mul (castN K j) (castN K j)) = u; lib_ring
  | Or.inr hdis =>
    exfalso
    have hdA : Dist (lstF K fA m) := dist_lstF K fA m (fun i j hij hj => sq_inj K k hp hc hK h10 m hk i j hij hj) m (Nat.le_refl m)
    have hn0 := nonres_ne_zero K n h10 m hm hn
    have hdB : Dist (lstF K fB m) := dist_lstF K fB m (fun i j hij hj e => by
      apply sq_inj K k hp hc hK h10 m hk i j hij hj
      have e2 : K.mul n (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j)))) = K.zero := by
        have e' : K.add c (K.mul n (K.mul (castN K i) (castN K i))) = K.add c (K.mul n (K.mul (castN K j) (castN K j))) := e
        calc K.mul n (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j))))
            = K.add (K.add c (K.mul n (K.mul (castN K i) (castN K i)))) (K.neg (K.add c (K.mul n (K.mul (castN K j) (castN K j))))) := by
              generalize K.mul (castN K i) (castN K i) = u; generalize K.mul (castN K j) (castN K j) = v; lib_ring
          _ = K.zero := by rw [e']; generalize K.add c (K.mul n (K.mul (castN K j) (castN K j))) = u; lib_ring
      cases hK _ _ e2 with
      | inl h => exact absurd h hn0
      | inr h =>
        calc K.mul (castN K i) (castN K i)
            = K.add (K.add (K.mul (castN K i) (castN K i)) (K.neg (K.mul (castN K j) (castN K j)))) (K.mul (castN K j) (castN K j)) := by
              generalize K.mul (castN K i) (castN K i) = u; generalize K.mul (castN K j) (castN K j) = v; lib_ring
          _ = K.mul (castN K j) (castN K j) := by rw [h]; generalize K.mul (castN K j) (castN K j) = v; lib_ring) m (Nat.le_refl m)
    have hd := LibPairList.dist_app _ _ hdA hdB (fun a ha b hb => hdis b hb a ha)
    have hsub := LibDist.sub_len _ (LibCastNChar.fpl K (k + 1)) hd (fun x _ =>
      match LibPtFpFix.fix_prime K k hp hc hK h10 x (hall x) with
      | ⟨i, hi, e⟩ => by rw [e]; exact LibCastNChar.castN_mem_fpl K (k + 1) i hi)
    rw [LibPairList.len_app, len_lstF, len_lstF, LibCastNChar.len_fpl, hk,
      show m + 1 + (m + 1) = 2 * m + 1 + 1 by lib_nat] at hsub
    exact Nat.not_succ_le_self _ hsub

include hp hc in
theorem quad_nrm_surj (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (c : R) :
    ∃ a b : R, LibNormFp.nrmF (quad K n) k (a, b) (1 + 1) = emb K c :=
  match norm_surj K n k hp hc hK h10 m hm hk hall hn c with
  | ⟨a, b, h⟩ => ⟨a, b, by rw [LibQuadNormTr.quad_nrm2 K n k hp hc m hk hn a b (hall a) (hall b), h]⟩

end LibQuadNormSurj

#print axioms LibQuadNormSurj.nonres_ne_zero
#print axioms LibQuadNormSurj.norm_surj
#print axioms LibQuadNormSurj.quad_nrm_surj
