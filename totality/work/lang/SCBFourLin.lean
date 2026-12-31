/-
  lang/SCBFourLin — SC_MAP step S11-B6 (Fourier route): the signed Fourier map is linear. On coefficient functions
  (Fs of lang/SCBFourSg)
      F(f + h) = F f + F h,   F(c f) = c F f,   F 0 = 0                                          (four_add, four_smul, four_zero)
  so F is a linear endomorphism of Λ^*(R^(2g)), i.e. a correspondence matrix (lang/SCBLinMat) — the object whose
  algebraicity is the open step B6.
    four_add, four_smul, four_zero
  Lean 4 core plus lang/SCBFourH; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourH

namespace SCBFourLin

open DetChain LibRing SCBFourSg SCBFourH

section
variable {R : Type} (K : CRing R)

/-- **F(f + h) = F f + F h.** -/
theorem four_add (f h : List Nat → R) (t : List Nat) :
    Fs K (fun u => K.add (f u) (h u)) t = K.add (Fs K f t) (Fs K h t) :=
  cn_add K (par (phs t)) (f (phs t)) (h (phs t))

/-- **F(c f) = c F f.** -/
theorem four_smul (c : R) (f : List Nat → R) (t : List Nat) :
    Fs K (fun u => K.mul c (f u)) t = K.mul c (Fs K f t) :=
  cn_mul K (par (phs t)) c (f (phs t))

/-- **F 0 = 0.** -/
theorem four_zero (t : List Nat) : Fs K (fun _ => (K.zero : R)) t = K.zero :=
  cn_zero K (par (phs t))

end

end SCBFourLin

#print axioms SCBFourLin.four_add
#print axioms SCBFourLin.four_smul
#print axioms SCBFourLin.four_zero
