/-
  ym/FamGam — T45C-g5 step 9 (route (1)): the centred correlation of finite families is the bilinear sum of the
  centred correlations of their members.  With z = Z_N(1) and Γ(F, G) = z (z Z_N(F G) − Z_N(F) Z_N(G)) (CSCen.gam),
      Γ(lin A, lin B) = Σ_i Σ_j c_i d_j Γ(F_i, G_j).
    gam_add1, gam_add2   Γ is additive in (m_s, c) and in (m_t, c)
    sumZ_app             Σ over a concatenation
    gam_row              one row: Γ(c F, lin B) = Σ_j c d_j Γ(F, G_j)
    gam_fam              the bilinear expansion
  Lean 4 core only, no axioms.
-/
import ym.FamLin
import ym.CSCen

namespace FamGam

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP FamLin

theorem gam_add1 (z a a' m c c' : Q) :
    CSCen.gam z (ratR.add a a') m (ratR.add c c') = ratR.add (CSCen.gam z a m c) (CSCen.gam z a' m c') := by
  unfold CSCen.gam; lib_ring

theorem gam_add2 (z m a a' c c' : Q) :
    CSCen.gam z m (ratR.add a a') (ratR.add c c') = ratR.add (CSCen.gam z m a c) (CSCen.gam z m a' c') := by
  unfold CSCen.gam; lib_ring

theorem gam_zero1 (z m : Q) : CSCen.gam z ratR.zero m ratR.zero = ratR.zero := by
  unfold CSCen.gam; lib_ring

theorem gam_zero2 (z m : Q) : CSCen.gam z m ratR.zero ratR.zero = ratR.zero := by
  unfold CSCen.gam; lib_ring

theorem gam_scale (z x y a b c : Q) :
    CSCen.gam z (ratR.mul x a) (ratR.mul y b) (ratR.mul (ratR.mul x y) c) = ratR.mul (ratR.mul x y) (CSCen.gam z a b c) := by
  unfold CSCen.gam; lib_ring

section
variable (G : GG) (h : MP → Q) (H : Nat) (β : Q) (N : Nat)

/-- Γ(F, G) at order N -/
def gamZ (F F' : MP) : Q :=
  CSCen.gam (ZNG G h H β (mpC oneQ) N) (ZNG G h H β F N) (ZNG G h H β F' N) (ZNG G h H β (mpMul F F') N)

/-- one row Σ_j c d_j Γ(F, G_j) -/
def gRow (u : Q × MP) : List (Q × MP) → Q
  | [] => zeroQ
  | v :: t => addQ (mulQ (mulQ u.1 v.1) (gamZ G h H β N u.2 v.2)) (gRow u t)

/-- Σ_i Σ_j c_i d_j Γ(F_i, G_j) -/
def gSum (B : List (Q × MP)) : List (Q × MP) → Q
  | [] => zeroQ
  | u :: t => addQ (gRow G h H β N u B) (gSum B t)

theorem sumZ_app (B : List (Q × MP)) : ∀ A, sumZ G h H β N (appF A B) = ratR.add (sumZ G h H β N A) (sumZ G h H β N B)
  | [] => by
    show sumZ G h H β N B = ratR.add ratR.zero (sumZ G h H β N B)
    generalize sumZ G h H β N B = w; lib_ring
  | u :: t => by
    show ratR.add (ratR.mul u.1 (ZNG G h H β u.2 N)) (sumZ G h H β N (appF t B)) =
      ratR.add (ratR.add (ratR.mul u.1 (ZNG G h H β u.2 N)) (sumZ G h H β N t)) (sumZ G h H β N B)
    rw [sumZ_app B t]
    generalize ratR.mul u.1 (ZNG G h H β u.2 N) = a; generalize sumZ G h H β N t = b
    generalize sumZ G h H β N B = c
    lib_ring

theorem gam_row (u : Q × MP) : ∀ B,
    CSCen.gam (ZNG G h H β (mpC oneQ) N) (ratR.mul u.1 (ZNG G h H β u.2 N)) (sumZ G h H β N B)
      (sumZ G h H β N (mapF u B)) = gRow G h H β N u B
  | [] => gam_zero2 _ _
  | v :: t => by
    show CSCen.gam (ZNG G h H β (mpC oneQ) N) (ratR.mul u.1 (ZNG G h H β u.2 N))
        (ratR.add (ratR.mul v.1 (ZNG G h H β v.2 N)) (sumZ G h H β N t))
        (ratR.add (ratR.mul (ratR.mul u.1 v.1) (ZNG G h H β (mpMul u.2 v.2) N)) (sumZ G h H β N (mapF u t))) =
      ratR.add (ratR.mul (ratR.mul u.1 v.1) (gamZ G h H β N u.2 v.2)) (gRow G h H β N u t)
    rw [gam_add2, gam_row u t, gam_scale]
    all_goals rfl

/-- **the bilinear expansion of the centred correlation of families** -/
theorem gam_fam (B : List (Q × MP)) : ∀ A,
    CSCen.gam (ZNG G h H β (mpC oneQ) N) (sumZ G h H β N A) (sumZ G h H β N B) (sumZ G h H β N (pairF A B)) =
      gSum G h H β N B A
  | [] => gam_zero1 _ _
  | u :: t => by
    show CSCen.gam (ZNG G h H β (mpC oneQ) N) (ratR.add (ratR.mul u.1 (ZNG G h H β u.2 N)) (sumZ G h H β N t))
        (sumZ G h H β N B) (sumZ G h H β N (appF (mapF u B) (pairF t B))) =
      ratR.add (gRow G h H β N u B) (gSum G h H β N B t)
    rw [sumZ_app, gam_add1, gam_row, gam_fam B t]

end

end FamGam

#print axioms FamGam.gam_add1
#print axioms FamGam.gam_add2
#print axioms FamGam.gam_scale
#print axioms FamGam.sumZ_app
#print axioms FamGam.gam_row
#print axioms FamGam.gam_fam
