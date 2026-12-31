/-
  lib/Sym2CoefTP.lean — T46 shared library, cycle 794 (G733): characteristic coefficients of Sym² (any 2×2, any commutative ring) — read off in the truncated polynomial ring.

    coeff_neg        coeff (−u) k = −coeff u k
    coeff_poly3      [X^k](1 − ι(c₁)X + ι(c₂)X² − ι(c₃)X³) = (1, −c₁, c₂, −c₃, 0, …)_k
    s2_c1, s2_c2, s2_c3   c₁(Sym²A) = t² − d, c₂(Sym²A) = d(t² − d), c₃(Sym²A) = d³   (t = tr A, d = det A)
  (Sym2Euler.det_sym2_euler written in TP 3 with ιA, X and read off with coeff_char.)
  Lean 4 core only, no axioms.
-/
import lib.EllL
import lib.Sym2Euler

namespace LibSym2CoefTP
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibSym2

variable {R : Type} (K : CRing R)

theorem coeff_neg (N : Nat) (u : TP R N) (k : Nat) (hk : k ≤ N) : coeff K N ((tpR K N).neg u) k = K.neg (coeff K N u k) :=
  coeff_build K N _ k hk

def P3 (N : Nat) (c1 c2 c3 : R) : TP R N :=
  (tpR K N).add ((tpR K N).add ((tpR K N).add (tpR K N).one ((tpR K N).neg ((tpR K N).mul (iota K N c1) (pw (tpR K N) (X K N) 1))))
    ((tpR K N).mul (iota K N c2) (pw (tpR K N) (X K N) 2))) ((tpR K N).neg ((tpR K N).mul (iota K N c3) (pw (tpR K N) (X K N) 3)))

theorem coeff_P3 (N : Nat) (c1 c2 c3 : R) (k : Nat) (hk : k ≤ N) :
    coeff K N (P3 K N c1 c2 c3) k
      = K.add (K.add (K.add (dl K K.one k) (K.neg (K.mul c1 (dj K 1 k)))) (K.mul c2 (dj K 2 k))) (K.neg (K.mul c3 (dj K 3 k))) := by
  unfold P3
  rw [coeff_add K N _ _ k hk, coeff_add K N _ _ k hk, coeff_add K N _ _ k hk, coeff_neg K N _ k hk, coeff_neg K N _ k hk,
    coeff_iota_mul K N _ _ k hk, coeff_iota_mul K N _ _ k hk, coeff_iota_mul K N _ _ k hk,
    coeff_X_pow K N 1 k hk, coeff_X_pow K N 2 k hk, coeff_X_pow K N 3 k hk]
  show K.add (K.add (K.add (coeff K N (build N (dl K K.one)) k) _) _) _ = _
  rw [coeff_build K N _ k hk]

variable (A : Nat → Nat → R)

theorem Dm_s2 : LibTPDirichlet.Dm K 3 3 (s2 K A) = P3 K 3 (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  refine Eq.trans (LibDet.det_ext (tpR K 3) 3 _ (LibSym2Euler.im3 (tpR K 3) (fun i j => iota K 3 (A i j)) (X K 3)) (fun i j _ _ => ?_)) ?_
  · exact congrArg (fun z => (tpR K 3).add (LibDet.idM (tpR K 3) i j) ((tpR K 3).neg ((tpR K 3).mul (X K 3) z)))
      (LibCharSymConj.iota_s2 K 3 A i j)
  · rw [LibSym2Euler.det_sym2_euler]
    unfold P3
    repeat (first | rw [iota_mul K 3] | rw [iota_add K 3] | rw [iota_neg K 3])
    generalize iota K 3 (A 0 0) = p; generalize iota K 3 (A 0 1) = q; generalize iota K 3 (A 1 0) = r'
    generalize iota K 3 (A 1 1) = s; generalize X K 3 = x; generalize tpR K 3 = T; lib_ring

theorem sgc (k : Nat) (hk : k ≤ 3) : K.mul (LibDet.sg K k) (LibCharPolyC.c K k 3 (s2 K A))
    = coeff K 3 (P3 K 3 (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) k := by
  rw [← Dm_s2, LibTPHecke.coeff_char_all K 3 3 k hk]

theorem s2_c1 : LibCharPolyC.c K 1 3 (s2 K A) = (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) := by
  have h := sgc K A 1 (by decide)
  rw [coeff_P3 K 3 _ _ _ 1 (by decide)] at h
  show _ = _
  have : LibCharPolyC.c K 1 3 (s2 K A) = K.mul (K.neg K.one) (K.mul (LibDet.sg K 1) (LibCharPolyC.c K 1 3 (s2 K A))) := by
    show _ = K.mul (K.neg K.one) (K.mul (K.mul K.one (K.neg K.one)) _); generalize LibCharPolyC.c K 1 3 (s2 K A) = v; lib_ring
  rw [this, h]
  show K.mul (K.neg K.one) (K.add (K.add (K.add K.zero (K.neg (K.mul _ K.one))) (K.mul _ K.zero)) (K.neg (K.mul _ K.zero))) = _
  lib_ring

theorem s2_c2 : LibCharPolyC.c K 2 3 (s2 K A) = (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) := by
  have h := sgc K A 2 (by decide)
  rw [coeff_P3 K 3 _ _ _ 2 (by decide)] at h
  have : LibCharPolyC.c K 2 3 (s2 K A) = K.mul (LibDet.sg K 2) (LibCharPolyC.c K 2 3 (s2 K A)) := by
    show _ = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) _; generalize LibCharPolyC.c K 2 3 (s2 K A) = v; lib_ring
  rw [this, h]
  show K.add (K.add (K.add K.zero (K.neg (K.mul _ K.zero))) (K.mul _ K.one)) (K.neg (K.mul _ K.zero)) = _
  lib_ring

theorem s2_c3 : LibCharPolyC.c K 3 3 (s2 K A) = (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  have h := sgc K A 3 (by decide)
  rw [coeff_P3 K 3 _ _ _ 3 (by decide)] at h
  have : LibCharPolyC.c K 3 3 (s2 K A) = K.mul (K.neg K.one) (K.mul (LibDet.sg K 3) (LibCharPolyC.c K 3 3 (s2 K A))) := by
    show _ = K.mul (K.neg K.one) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _)
    generalize LibCharPolyC.c K 3 3 (s2 K A) = v; lib_ring
  rw [this, h]
  show K.mul (K.neg K.one) (K.add (K.add (K.add K.zero (K.neg (K.mul _ K.zero))) (K.mul _ K.zero)) (K.neg (K.mul _ K.one))) = _
  lib_ring

end LibSym2CoefTP

#print axioms LibSym2CoefTP.s2_c1
#print axioms LibSym2CoefTP.s2_c2
#print axioms LibSym2CoefTP.s2_c3

#print axioms LibSym2CoefTP.coeff_neg
#print axioms LibSym2CoefTP.coeff_P3
#print axioms LibSym2CoefTP.Dm_s2
#print axioms LibSym2CoefTP.sgc
