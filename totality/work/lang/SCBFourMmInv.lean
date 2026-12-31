/-
  lang/SCBFourMmInv — SC_MAP step S11-B6 (Fourier route): moving an invertible isogeny pullback through F. If c c' = 1,
  then from [c]^* F [c]^* = c^(2g) F (lang/SCBFourMm.four_mm)
      F [c]^* = c^(2g) [c']^* F        on valid digit lists                                      (four_mm_inv)
  i.e. F conjugates [c]^* into c^(2g) ([c]^*)^(−1). Also [1]^* = id (one_cpw). This is the form in which the
  compatibility of F with the isogenies [c] would transport an algebraic representative of F (B6, still open).
    one_cpw, four_mm_inv
  Lean 4 core plus lang/SCBFourMm; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourMm

namespace SCBFourMmInv

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtMm SCBFourSg SCBFourPD SCBFourH SCBExtMmSig SCBFourMm

section
variable {R : Type} (K : CRing R)

theorem one_cpw : ∀ n, cpw K K.one n = (K.one : R)
  | 0 => rfl
  | n + 1 => by
    show K.mul K.one (cpw K K.one n) = K.one
    rw [one_cpw n]
    lib_ring

/-- **F [c]^* = c^(2g) [c']^* F when c' c = 1.** -/
theorem four_mm_inv (c c' : R) (hc : K.mul c' c = K.one) (g : Nat) (f : List Nat → R) (s : List Nat) (hs : Valid g s) :
    Fs K (mmA K c f) s = K.mul (cpw K c (g + g)) (mmA K c' (Fs K f) s) := by
  have h1 : cpw K (K.mul c' c) (D s) = K.one := by rw [hc, one_cpw]
  have e : Fs K (mmA K c f) s = K.mul (cpw K c' (D s)) (mmA K c (Fs K (mmA K c f)) s) := by
    show _ = K.mul (cpw K c' (D s)) (K.mul (cpw K c (D s)) (Fs K (mmA K c f) s))
    have e1 : K.mul (cpw K c' (D s)) (K.mul (cpw K c (D s)) (Fs K (mmA K c f) s))
        = K.mul (K.mul (cpw K c' (D s)) (cpw K c (D s))) (Fs K (mmA K c f) s) := by lib_ring
    rw [e1, ← cpw_mul K c' c (D s), h1]
    lib_ring
  rw [e, four_mm K c g f s hs]
  show K.mul (cpw K c' (D s)) (K.mul (cpw K c (g + g)) (Fs K f s)) = K.mul (cpw K c (g + g)) (K.mul (cpw K c' (D s)) (Fs K f s))
  lib_ring

end

end SCBFourMmInv

#print axioms SCBFourMmInv.one_cpw
#print axioms SCBFourMmInv.four_mm_inv
