/-
  ym/FTele — T45, G56e-4b: the telescoping frame for the Gaussian-weight sum F of BRed3.
    tele_lo    T e ≥ G e − G (e+1) for all e   ⇒   Σ_{e<n} T e ≥ G 0 − G n
    tele_pos   … and G n ≤ 0                    ⇒   Σ_{e<n} T e ≥ G 0
    term_fac   T e = a_e·τ_e, G e = p_e·a_e, a_{e+1} = ρ_e·a_e, a_e ≥ 0, τ_e − p_e + p_{e+1}ρ_e ≥ 0  ⇒  T e ≥ G e − G (e+1)
  The intended choice (numerics, OPEN_LEMMAS G56e-4b): a_e = y^{4e²+4je}, p_e = θ − e − 2e(e+j)(1−y), θ ≤ 1/2.
  Lean 4 core only, no axioms.
-/
import ym.DiagWin
import ym.N0CellC
import ym.DiagCIg

namespace FTele

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tele_lo (T G : Nat → R) (h : ∀ e, O.le (K.add (G e) (K.neg (G (e + 1)))) (T e)) :
    ∀ n, O.le (K.add (G 0) (K.neg (G n))) (QBinom.sumN K T n)
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.add (G 0) (K.neg (G 0)) = K.zero
    generalize G 0 = a; lib_ring
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ (tele_lo T G h n) (h n)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) s
    generalize G 0 = a; generalize G n = b; generalize G (n + 1) = c
    lib_ring

theorem tele_pos (T G : Nat → R) (h : ∀ e, O.le (K.add (G e) (K.neg (G (e + 1)))) (T e)) (n : Nat)
    (hn : O.le (G n) K.zero) : O.le (G 0) (QBinom.sumN K T n) := by
  have t := tele_lo K O T G h n
  have m := AltSum.le_sub K O _ _ hn
  have s := O.add_le_add _ _ _ _ (O.le_refl (G 0)) m
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t))
  · generalize G 0 = a; lib_ring
  · generalize G 0 = a; generalize G n = b; lib_ring

theorem term_fac (a0 a1 tau p0 p1 rho : R) (ha : O.le K.zero a0) (h1 : a1 = K.mul rho a0)
    (hc : O.le K.zero (K.add (K.add tau (K.neg p0)) (K.mul p1 rho))) :
    O.le (K.add (K.mul p0 a0) (K.neg (K.mul p1 a1))) (K.mul a0 tau) := by
  have m := O.mul_nonneg _ _ ha hc
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_)
  rw [h1]; lib_ring

end FTele

#print axioms FTele.tele_lo
#print axioms FTele.tele_pos
#print axioms FTele.term_fac
