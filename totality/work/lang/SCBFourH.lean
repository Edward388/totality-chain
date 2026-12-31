/-
  lang/SCBFourH — SC_MAP step S11-B6 (Fourier route): the Fourier map reverses the weight. For the signed Fourier map F
  of lang/SCBFourSg and the weight operator H (degree − g, lang/SCBExtSl2.Hg),
      H(φ s) = − H(s)                                                                        (Hg_phs)
      F (H · F f) = (−1)^g (−H) f       on valid digit lists                                  (four_H)
  so with F L F = (−1)^(g−1) Λ (fourS_conj) and F Λ F = (−1)^(g−1) L (lang/SCBFourDual) the Fourier map carries the
  sl_2 triple (L, H, Λ) to (±Λ, −H, ±L). B6 stays open: what remains is the algebraicity of exp(θ).
    hw_ph, Hg_phs, cn_mul, four_H
  Lean 4 core plus lang/SCBFourSg; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourSg

namespace SCBFourH

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBFourSg

section
variable {R : Type} (K : CRing R)

theorem nn1 : K.one = K.neg (K.neg K.one) := by lib_ring
theorem nz : K.zero = K.neg K.zero := by lib_ring

theorem hw_ph : ∀ d, d < 4 → hw K (ph d) = K.neg (hw K d)
  | 0, _ => nn1 K
  | 1, _ => nz K
  | 2, _ => nz K
  | 3, _ => rfl
  | n + 4, h => (lt4_absurd n h).elim

theorem nadd2 (x y : R) : K.add (K.neg x) (K.neg y) = K.neg (K.add x y) := by lib_ring

/-- **H(φ s) = − H(s).** -/
theorem Hg_phs : ∀ g s, Valid g s → Hg K g (phs s) = K.neg (Hg K g s)
  | 0, _, _ => nz K
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have hv : d < 4 ∧ Valid g t := h
    show K.add (hw K (ph d)) (Hg K g (phs t)) = K.neg (K.add (hw K d) (Hg K g t))
    rw [hw_ph K d hv.1, Hg_phs g t hv.2]
    exact nadd2 K _ _

theorem mneg (x y : R) : K.neg (K.mul x y) = K.mul x (K.neg y) := by lib_ring

theorem cn_mul : ∀ (p : Bool) (x y : R), cn K p (K.mul x y) = K.mul x (cn K p y)
  | true, x, y => mneg K x y
  | false, _, _ => rfl

/-- **F (H · F f) = (−1)^g (−H) f.** -/
theorem four_H (g : Nat) (f : List Nat → R) (s : List Nat) (hs : Valid g s) :
    Fs K (fun u => K.mul (Hg K g u) (Fs K f u)) s = cn K (pg g) (K.mul (K.neg (Hg K g s)) (f s)) := by
  show cn K (par (phs s)) (K.mul (Hg K g (phs s)) (cn K (par (phs (phs s))) (f (phs (phs s)))))
    = cn K (pg g) (K.mul (K.neg (Hg K g s)) (f s))
  rw [phs_phs s, Hg_phs K g s hs, ← cn_mul, ← cn_bx, par_pair g s hs]

end

end SCBFourH

#print axioms SCBFourH.nn1
#print axioms SCBFourH.nz
#print axioms SCBFourH.hw_ph
#print axioms SCBFourH.nadd2
#print axioms SCBFourH.Hg_phs
#print axioms SCBFourH.mneg
#print axioms SCBFourH.cn_mul
#print axioms SCBFourH.four_H
