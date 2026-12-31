/-
  lang/SCBFourMm — SC_MAP step S11-B6 (Fourier route): the Fourier map against isogeny pullbacks. With the pullback
  [c]^* : e_s ↦ c^(deg s) e_s acting on coefficient vectors (mmA; lang/SCBExtMm) and the signed Fourier map F of
  lang/SCBFourSg (whose digit map is the Poincaré involution σ, lang/SCBFourPD),
      [c]^* F [c]^* = c^(2g) F        on valid digit lists                                       (four_mm)
  from c^(deg s) c^(deg σ s) = c^(2g) (lang/SCBExtMmSig). So for c invertible F intertwines [c]^* with c^(2g) ([c]^*)^(−1):
  the Fourier transform is compatible with the isogenies [c], as needed to transport its algebraicity (still open: B6)
  along isogenies.
    mmA, four_mm
  Lean 4 core plus lang/SCBFourPD, lang/SCBFourH and lang/SCBExtMmSig; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourPD
import lang.SCBFourH
import lang.SCBExtMmSig

namespace SCBFourMm

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtMm SCBFourSg SCBFourPD SCBFourH SCBExtMmSig

section
variable {R : Type} (K : CRing R)

/-- [c]^* on coefficient vectors: (mmA c f)(s) = c^(deg s) f(s). -/
def mmA (c : R) (f : List Nat → R) (s : List Nat) : R := K.mul (cpw K c (D s)) (f s)

/-- **[c]^* F [c]^* = c^(2g) F.** -/
theorem four_mm (c : R) (g : Nat) (f : List Nat → R) (s : List Nat) (hs : Valid g s) :
    mmA K c (Fs K (mmA K c f)) s = K.mul (cpw K c (g + g)) (Fs K f s) := by
  show K.mul (cpw K c (D s)) (cn K (par (phs s)) (K.mul (cpw K c (D (phs s))) (f (phs s))))
    = K.mul (cpw K c (g + g)) (cn K (par (phs s)) (f (phs s)))
  rw [phs_sig s,
    ← cn_mul K (par (sig s)) (cpw K c (D s)) (K.mul (cpw K c (D (sig s))) (f (sig s))),
    ← cn_mul K (par (sig s)) (cpw K c (g + g)) (f (sig s))]
  have e : K.mul (cpw K c (D s)) (K.mul (cpw K c (D (sig s))) (f (sig s)))
      = K.mul (K.mul (cpw K c (D s)) (cpw K c (D (sig s)))) (f (sig s)) := by lib_ring
  rw [e, mm_sig K c g s hs]

end

end SCBFourMm

#print axioms SCBFourMm.mmA
#print axioms SCBFourMm.four_mm
