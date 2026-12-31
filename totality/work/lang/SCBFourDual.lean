/-
  lang/SCBFourDual — SC_MAP step S11-B6 (Fourier route): the dual conjugation. For the signed Fourier map F of
  lang/SCBFourSg on the exterior model with g factors,
      F Λ F = (−1)^(g − 1) L        on valid digit lists                                   (fourS_dual)
  the mirror of fourS_conj (F L F = (−1)^(g − 1) Λ). Together with F F = (−1)^g (lang/SCBFourInv) the Fourier map
  exchanges L and Λ up to the same sign in both directions, so it carries the sl_2 triple (L, H, Λ) to (±Λ, −H, ±L).
  B6 stays open: what remains is the algebraicity of exp(θ) (the Chern character of the Poincare bundle).
    B4, aΛ_cn, Λg_cn, piece2, fourS_dual
  Lean 4 core plus lang/SCBFourSg; proofs by hand, no axioms.
-/
import lang.SCBFourSg

namespace SCBFourDual

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBFourSg

theorem B4 : ∀ P Q : Bool, bx (bx true P) (bx true Q) = bx P Q := by
  intro P Q
  cases P <;> cases Q <;> rfl

section
variable {R : Type} (K : CRing R)

theorem aΛ_cn (f : List Nat → R) (p : Bool) : ∀ d t, aΛ K (fun u => cn K p (f u)) d t = cn K p (aΛ K f d t)
  | 0, _ => rfl
  | 1, _ => (cn_zero K p).symm
  | 2, _ => (cn_zero K p).symm
  | 3, _ => (cn_zero K p).symm
  | _ + 4, _ => (cn_zero K p).symm

theorem Λg_cn : ∀ g (f : List Nat → R) (p : Bool) s, Λg K g (fun u => cn K p (f u)) s = cn K p (Λg K g f s)
  | 0, _, p, _ => (cn_zero K p).symm
  | _ + 1, _, p, [] => (cn_zero K p).symm
  | g + 1, f, p, d :: t => by
    have ih : Λg K g (fun u => cn K p (f (d :: u))) t = cn K p (Λg K g (fun u => f (d :: u)) t) :=
      Λg_cn g (fun u => f (d :: u)) p t
    show K.add (aΛ K (fun u => cn K p (f u)) d t) (Λg K g (fun u => cn K p (f (d :: u))) t)
      = cn K p (K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t))
    rw [aΛ_cn K f p d t, ih, cn_add]

/-- the L-side digit piece. -/
theorem piece2 (f : List Nat → R) (g : Nat) (t : List Nat) (hv : Valid g t) : ∀ d, d < 4 →
    cn K (bx (ep (ph d)) (par (phs t))) (aΛ K (Fs K f) (ph d) (phs t)) = cn K (pg g) (aL K f d t)
  | 0, _ => by
    show cn K (bx false (par (phs t))) K.zero = cn K (pg g) K.zero
    rw [cn_zero, cn_zero]
  | 1, _ => by
    show cn K (bx true (par (phs t))) K.zero = cn K (pg g) K.zero
    rw [cn_zero, cn_zero]
  | 2, _ => by
    show cn K (bx false (par (phs t))) K.zero = cn K (pg g) K.zero
    rw [cn_zero, cn_zero]
  | 3, _ => by
    show cn K (bx true (par (phs t))) (cn K (bx true (par (phs (phs t)))) (f (0 :: phs (phs t))))
      = cn K (pg g) (f (0 :: t))
    rw [phs_phs t, ← cn_bx, B4, par_pair g t hv]
  | n + 4, h => (lt4_absurd n h).elim

/-- **F Λ F = (−1)^(g − 1) L for the signed Fourier map.** -/
theorem fourS_dual : ∀ g (f : List Nat → R) s, Valid g s → Fs K (Λg K g (Fs K f)) s = cn K (sgn g) (Lg K g f s)
  | 0, _, _, _ => by
    show cn K _ K.zero = cn K true K.zero
    rw [cn_zero, cn_zero]
  | _ + 1, _, [], h => False.elim h
  | g + 1, f, d :: t, h => by
    have hv : d < 4 ∧ Valid g t := h
    have ih : cn K (par (phs t)) (Λg K g (Fs K (fun v => f (d :: v))) (phs t))
        = cn K (sgn g) (Lg K g (fun v => f (d :: v)) t) := fourS_dual g (fun v => f (d :: v)) t hv.2
    have hX : Λg K g (Fs K (fun v => f (d :: v))) (phs t)
        = cn K (par (phs t)) (cn K (sgn g) (Lg K g (fun v => f (d :: v)) t)) := by
      rw [← ih, cn_cn]
    have e : Λg K g (fun u => Fs K f (ph d :: u)) (phs t)
        = Λg K g (fun u => cn K (ep d) (Fs K (fun v => f (d :: v)) u)) (phs t) :=
      Λg_ext K g _ _ (fun u => by
        show cn K (bx (ep (ph (ph d))) (par (phs u))) (f (ph (ph d) :: phs u))
          = cn K (ep d) (cn K (par (phs u)) (f (d :: phs u)))
        rw [ph_ph d, cn_bx]) (phs t)
    have hA : Λg K g (fun u => Fs K f (ph d :: u)) (phs t)
        = cn K (ep d) (Λg K g (Fs K (fun v => f (d :: v))) (phs t)) := by
      rw [e]
      exact Λg_cn K g (Fs K (fun v => f (d :: v))) (ep d) (phs t)
    have h2 : cn K (bx (ep (ph d)) (par (phs t))) (cn K (ep d) (cn K (par (phs t))
        (cn K (sgn g) (Lg K g (fun v => f (d :: v)) t)))) = cn K (pg g) (Lg K g (fun v => f (d :: v)) t) := by
      rw [← cn_bx, ← cn_bx, ← cn_bx, B1, epd_pair d hv.1, sgn_succ]
    show cn K (bx (ep (ph d)) (par (phs t)))
        (K.add (aΛ K (Fs K f) (ph d) (phs t)) (Λg K g (fun u => Fs K f (ph d :: u)) (phs t)))
      = cn K (pg g) (K.add (aL K f d t) (Lg K g (fun u => f (d :: u)) t))
    rw [hA, hX, cn_add, cn_add, h2, piece2 K f g t hv.2 d hv.1]

end

end SCBFourDual

#print axioms SCBFourDual.B4
#print axioms SCBFourDual.aΛ_cn
#print axioms SCBFourDual.Λg_cn
#print axioms SCBFourDual.piece2
#print axioms SCBFourDual.fourS_dual
