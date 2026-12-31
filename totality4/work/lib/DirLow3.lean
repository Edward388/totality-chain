/-
  lib/DirLow3.lean — T46 shared library, cycle 798 (G739–G741): a(p³) and low Dirichlet coefficients of RS·Sym³.

    a_three     [X³] det(I − X·ιM)⁻¹ = c₁³ − 2c₁c₂ + c₃          (any n×n)
    rs_a1       a_{A⊗B}(p) = t₁t₂;  rs_a2: a_{A⊗B}(p²) = (t₁t₂)² − (d₂t₁² + d₁t₂² − 2d₁d₂)
    sym3_a1     a_{Sym³A}(p) = t³ − 2td;  sym3_a2: = c₁(Sym³)² − c₂(Sym³)
  Lean 4 core only, no axioms.
-/
import lib.Sym3CoefTP

namespace LibDirLow3
open DetChain LibRing LibNewton LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

/-- **a(p³) = c₁³ − 2c₁c₂ + c₃.** -/
theorem a_three (N n : Nat) (h3 : 3 ≤ N) (M : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N n M)) 3
      = K.add (K.add (K.mul (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)) (LibCharPolyC.c K 1 n M))
          (K.neg (K.mul (K.add K.one K.one) (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 2 n M))))) (LibCharPolyC.c K 3 n M) := by
  have h := hecke_rec K N n 3 h3 M
  have h0 : coeff K N (tinv K N (Dm K N n M)) 0 = K.one := by
    have := hecke_rec K N n 0 (Nat.zero_le N) M
    have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 0
        = K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 0) := rfl
    rw [e, LibCharPolyC.c0] at this
    have this' : K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 0) = K.one := this
    lib_lc K [this'] [K.one]
  have h1 := LibDirLow.a_one K N n (Nat.le_trans (by decide) h3) M
  have h2 := LibDirLow.a_two K N n (Nat.le_trans (by decide) h3) M
  have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 3
      = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 3))
          (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M)) (coeff K N (tinv K N (Dm K N n M)) 2))
            (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 n M)) (coeff K N (tinv K N (Dm K N n M)) 1))
              (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 n M))
                (coeff K N (tinv K N (Dm K N n M)) 0)))) := rfl
  rw [e, LibCharPolyC.c0, h0, h1, h2] at h
  have h' : K.add (K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 3))
      (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M))
          (K.add (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)) (K.neg (LibCharPolyC.c K 2 n M))))
        (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 n M)) (LibCharPolyC.c K 1 n M))
          (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 n M)) K.one))) = K.zero := h
  lib_lc K [h'] [K.one]

variable (A B : Nat → Nat → R)

theorem rs_a1 (N : Nat) (h1 : 1 ≤ N) : coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K A B))) 1
    = K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1)) := by
  rw [LibDirLow.a_one K N 4 h1, LibTensorCoefTP.k4_c1]

theorem rs_a2 (N : Nat) (h2 : 2 ≤ N) : coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K A B))) 2
    = K.add (K.mul (LibCharPolyC.c K 1 4 (LibKronDet.k4 K A B)) (LibCharPolyC.c K 1 4 (LibKronDet.k4 K A B)))
        (K.neg (LibCharPolyC.c K 2 4 (LibKronDet.k4 K A B))) := LibDirLow.a_two K N 4 h2 _

theorem sym3_a1 (N : Nat) (h1 : 1 ≤ N) : coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K A))) 1
    = LibCharPolyC.c K 1 4 (LibSym3.s3 K A) := LibDirLow.a_one K N 4 h1 _

theorem sym3_a2 (N : Nat) (h2 : 2 ≤ N) : coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K A))) 2
    = K.add (K.mul (LibCharPolyC.c K 1 4 (LibSym3.s3 K A)) (LibCharPolyC.c K 1 4 (LibSym3.s3 K A)))
        (K.neg (LibCharPolyC.c K 2 4 (LibSym3.s3 K A))) := LibDirLow.a_two K N 4 h2 _

end LibDirLow3

#print axioms LibDirLow3.a_three
#print axioms LibDirLow3.rs_a1
#print axioms LibDirLow3.sym3_a2

#print axioms LibDirLow3.rs_a2
#print axioms LibDirLow3.sym3_a1
