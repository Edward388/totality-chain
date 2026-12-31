/-
  lib/DirLow.lean — T46 shared library, cycle 795 (G734): low Dirichlet coefficients (any n×n) and the Sym² version.

    a_one      [X¹] det(I − X·ιM)⁻¹ = c₁(M)
    a_two      [X²] det(I − X·ιM)⁻¹ = c₁(M)² − c₂(M)
    sym2_a1    a_{Sym²A}(p) = t² − d
    sym2_a2    a_{Sym²A}(p²) = (t² − d)² − d(t² − d)
  Lean 4 core only, no axioms.
-/
import lib.Sym2CoefTP

namespace LibDirLow
open DetChain LibRing LibNewton LibTPoly LibTPInv LibTPDirichlet LibSym2

variable {R : Type} (K : CRing R)

/-- **a(p) = c₁.** -/
theorem a_one (N n : Nat) (h1 : 1 ≤ N) (M : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N n M)) 1 = LibCharPolyC.c K 1 n M := by
  have h := hecke_rec K N n 1 h1 M
  have h0 : coeff K N (tinv K N (Dm K N n M)) 0 = K.one := by
    have := hecke_rec K N n 0 (Nat.zero_le N) M
    have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 0
        = K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 0) := rfl
    rw [e, LibCharPolyC.c0] at this
    have this' : K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 0) = K.one := this
    lib_lc K [this'] [K.one]
  have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 1
      = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 1))
          (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M)) (coeff K N (tinv K N (Dm K N n M)) 0)) := rfl
  rw [e, LibCharPolyC.c0, h0] at h
  have h' : K.add (K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 1))
      (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M)) K.one) = K.zero := h
  lib_lc K [h'] [K.one]

/-- **a(p²) = c₁² − c₂.** -/
theorem a_two (N n : Nat) (h2 : 2 ≤ N) (M : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N n M)) 2
      = K.add (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)) (K.neg (LibCharPolyC.c K 2 n M)) := by
  have h := hecke_rec K N n 2 h2 M
  have h0 : coeff K N (tinv K N (Dm K N n M)) 0 = K.one := by
    have := hecke_rec K N n 0 (Nat.zero_le N) M
    have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 0
        = K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 0) := rfl
    rw [e, LibCharPolyC.c0] at this
    have this' : K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 0) = K.one := this
    lib_lc K [this'] [K.one]
  have h1 := a_one K N n (Nat.le_trans (by decide) h2) M
  have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 2
      = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 2))
          (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M)) (coeff K N (tinv K N (Dm K N n M)) 1))
            (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 n M)) (coeff K N (tinv K N (Dm K N n M)) 0))) := rfl
  rw [e, LibCharPolyC.c0, h0, h1] at h
  have h' : K.add (K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 2))
      (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M)) (LibCharPolyC.c K 1 n M))
        (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 n M)) K.one)) = K.zero := h
  lib_lc K [h'] [K.one]

variable (A : Nat → Nat → R)

theorem sym2_a1 (N : Nat) (h1 : 1 ≤ N) : coeff K N (tinv K N (Dm K N 3 (s2 K A))) 1
    = K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  rw [a_one K N 3 h1, LibSym2CoefTP.s2_c1]

theorem sym2_a2 (N : Nat) (h2 : 2 ≤ N) : coeff K N (tinv K N (Dm K N 3 (s2 K A))) 2
    = K.add (K.mul (LibCharPolyC.c K 1 3 (s2 K A)) (LibCharPolyC.c K 1 3 (s2 K A))) (K.neg (LibCharPolyC.c K 2 3 (s2 K A))) :=
  a_two K N 3 h2 _

end LibDirLow

#print axioms LibDirLow.a_one
#print axioms LibDirLow.a_two
#print axioms LibDirLow.sym2_a1

#print axioms LibDirLow.sym2_a2
