/-
  lib/DirRSSelf.lean — T46 shared library, cycle 804 (G749): global L(π × π) = L(Sym²π)·L(ω_π).

    Dm_AA       in TP N, det(I − X·ι(A⊗A)) = det(I − X·ι Sym²A)·(1 − ι(d)X)     (SymTensor.euler_AA)
    rs_self     multiplicative f (A⊗A), g (Sym²A), h (1×1 (det A_p)): f = g ⋆ h   (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirCG
import lib.SymTensor

namespace LibDirRSSelf
open DetChain LibRing LibTPoly LibTPChar LibTPInv LibTPDirichlet LibPrimePow LibSym2

variable {R : Type} (K : CRing R)

abbrev dt (A : Nat → Nat → R) : R := K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))

theorem Dm_AA (N : Nat) (A : Nat → Nat → R) :
    Dm K N 4 (LibKronDet.k4 K A A) = (tpR K N).mul (Dm K N 3 (s2 K A)) (Dm K N 1 (fun _ _ => dt K A)) := by
  have h := LibSymTensor.euler_AA (tpR K N) (fun i j => iota K N (A i j)) (X K N)
  refine Eq.trans (LibDet.det_ext (tpR K N) 4 _ (LibTensorEuler.imk (tpR K N) (fun i j => iota K N (A i j)) (fun i j => iota K N (A i j)) (X K N))
    (fun i j _ _ => ?_)) ?_
  · exact congrArg (fun z => (tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) z))) (iota_mul K N _ _)
  · refine h.trans ?_
    congr 1
    · exact LibDet.det_ext (tpR K N) 3 _ _ (fun i j _ _ =>
        congrArg (fun z => (tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) z)))
          (LibCharSymConj.iota_s2 K N A i j).symm)
    · rw [LibDirGL2.Dm1]
      unfold LibTPLocal.fac
      rw [iota_add K N, iota_neg K N, iota_mul K N, iota_mul K N]

/-- **Global RS self-product.** -/
theorem rs_self (Ap : Nat → Nat → Nat → R) (f g h : Nat → R)
    (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g) (hh : LibDirConv.Mult K h)
    (hfl : ∀ p k, Prime p → f (p ^ k) = coeff K k (tinv K k (Dm K k 4 (LibKronDet.k4 K (Ap p) (Ap p)))) k)
    (hgl : ∀ p j N, Prime p → j ≤ N → g (p ^ j) = coeff K N (tinv K N (Dm K N 3 (s2 K (Ap p)))) j)
    (hhl : ∀ p j N, Prime p → j ≤ N → h (p ^ j) = coeff K N (tinv K N (Dm K N 1 (fun _ _ => dt K (Ap p)))) j) :
    ∀ x, 0 < x → f x = LibDirConv.dconv K g h x := fun x hx =>
  LibMultUnique.mult_unique K f _ hf (LibDirConv.dconv_mult K g h hg hh)
    (fun p k hp => by
      rw [hfl p k hp, LibDirLocal.dconv_local_mul K hp k 3 1 k (Nat.le_refl k) (s2 K (Ap p)) (fun _ _ => dt K (Ap p)) g h
        (fun j hj => hgl p j k hp hj) (fun j hj => hhl p j k hp hj)]
      exact congrArg (fun T => coeff K k (tinv K k T) k) (Dm_AA K k (Ap p)))
    x x (Nat.le_refl x) hx

end LibDirRSSelf

#print axioms LibDirRSSelf.Dm_AA
#print axioms LibDirRSSelf.rs_self
