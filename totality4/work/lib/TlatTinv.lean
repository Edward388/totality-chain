/-
  lib/TlatTinv.lean — T46 shared library: Hecke operators preserve invariance under the translations T^b alone.
  For valid x, y with U_x T^b = γ' U_y and det γ' = 1, the matrix γ' is upper triangular with diagonal entries
  A_x / A_y > 0 and D_x / D_y > 0 whose product is 1, hence γ' = T^(γ'_01).
    unipotent_of     U_x T^b = γ' U_y, det γ' = 1 ⇒ γ' = e12 (γ'.m01)
    tlat_Tinv        f(T^b ω) = f(ω) for all b, ω ⇒ (T_n f)(T^b ω) = (T_n f)(ω)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatG0
import lib.TlatOne

namespace LibTlatTinv
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeBox LibHeckeSum
  LibHeckeLattice

theorem pos_cast_ne_neg (a b : Nat) (ha : 0 < a) (h : (a : Int) = Z.neg (b : Int)) : False := by
  have e : ((a + b : Nat) : Int) = 0 := by
    rw [Int.natCast_add, h]; show Z.add (Z.neg (b : Int)) (b : Int) = Z.zero; lib_ring
  have e' : a + b = 0 := Int.ofNat.inj e
  cases a with
  | zero => exact Nat.lt_irrefl 0 ha
  | succ a => exact Nat.noConfusion ((Nat.succ_add a b).symm.trans e')

/-- The unit factor of a positive natural multiple is 1. -/
theorem unit_pos (g : Int) (A A' : Nat) (hA : 0 < A) (h : (A : Int) = Z.mul g (A' : Int)) (hu : g.natAbs = 1) : g = Z.one := by
  cases Int.natAbs_eq g with
  | inl e => rw [e, hu]; rfl
  | inr e =>
    rw [e, hu] at h
    exact absurd (pos_cast_ne_neg A A' hA (h.trans (by show Z.mul (Z.neg Z.one) (A' : Int) = _; lib_ring))) id

theorem unipotent_of {n : Nat} {x y : Tri} (hx : validB n x = true) (hy : validB n y = true) (b : Int) {g : M2 Int}
    (hg : det2 Z g = Z.one) (e : mmul Z (Ut x) (e12 Z b) = mmul Z g (Ut y)) : g = e12 Z g.m01 := by
  obtain ⟨hx1, _⟩ := valid_spec hx
  obtain ⟨hy1, _⟩ := valid_spec hy
  have e00 : Z.add (Z.mul (x.1 : Int) Z.one) (Z.mul (x.2.1 : Int) Z.zero) = Z.add (Z.mul g.m00 (y.1 : Int)) (Z.mul g.m01 Z.zero) :=
    congrArg M2.m00 e
  have e10 : Z.add (Z.mul Z.zero Z.one) (Z.mul (x.2.2 : Int) Z.zero) = Z.add (Z.mul g.m10 (y.1 : Int)) (Z.mul g.m11 Z.zero) :=
    congrArg M2.m10 e
  have e11 : Z.add (Z.mul Z.zero b) (Z.mul (x.2.2 : Int) Z.one) = Z.add (Z.mul g.m10 (y.2.1 : Int)) (Z.mul g.m11 (y.2.2 : Int)) :=
    congrArg M2.m11 e
  have hc : g.m10 = Z.zero := LibHeckeUniq.c_zero g.m10 y.1 (pos_l hy1) (by
    rw [show Z.mul g.m10 (y.1 : Int) = Z.add (Z.mul g.m10 (y.1 : Int)) (Z.mul g.m11 Z.zero) by lib_ring, ← e10]; lib_ring)
  have hA : (x.1 : Int) = Z.mul g.m00 (y.1 : Int) := by
    rw [show (x.1 : Int) = Z.add (Z.mul (x.1 : Int) Z.one) (Z.mul (x.2.1 : Int) Z.zero) by lib_ring, e00]; lib_ring
  have hD : (x.2.2 : Int) = Z.mul g.m11 (y.2.2 : Int) := by
    rw [show (x.2.2 : Int) = Z.add (Z.mul Z.zero b) (Z.mul (x.2.2 : Int) Z.one) by lib_ring, e11, hc]; lib_ring
  have hdet : Z.mul g.m00 g.m11 = Z.one := by
    have h' : Z.add (Z.mul g.m00 g.m11) (Z.neg (Z.mul g.m01 g.m10)) = Z.one := hg
    rw [hc] at h'
    rw [← h']; lib_ring
  have habs : g.m00.natAbs * g.m11.natAbs = 0 + 1 := by
    calc g.m00.natAbs * g.m11.natAbs = (Z.mul g.m00 g.m11).natAbs := (LibNormPiA.natAbs_mul _ _).symm
      _ = 0 + 1 := by rw [hdet]; rfl
  have h1 : g.m00.natAbs = 1 := LibTlatOne.eq_one_of_mul habs
  have h2 : g.m11.natAbs = 1 := LibTlatOne.eq_one_of_mul (by rw [Nat.mul_comm]; exact habs)
  have ga := unit_pos g.m00 x.1 y.1 (pos_l hx1) hA h1
  have gd := unit_pos g.m11 x.2.2 y.2.2 (pos_r hx1) hD h2
  obtain ⟨a, b', c, d⟩ := g
  dsimp only at ga gd hc ⊢
  subst ga; subst gd; subst hc
  rfl

variable {V : Type} (K : CRing V)

/-- **T_n preserves invariance under all translations T^b.** -/
theorem tlat_Tinv (n : Nat) (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (b : Int) (ω : V × V) :
    Tlat K n f (actC K (e12 Z b) ω) = Tlat K n f ω := by
  unfold Tlat
  rw [sum_ext (toSemi K) _ (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (mmul Z (Ut x) (e12 Z b)) ω)))
    (fun x => by rw [actC_mul])]
  refine rel_sum' (toSemi K) (rB n (e12 Z b)) (box (n + 2)) (box (n + 2)) _ _ (fun x => ?_) (fun y => ?_) (fun x y hr => ?_)
  · cases hv : validB n x with
    | true => rw [count_x n (e12 Z b) (det_e12 Z b) x hv (toSemi K)]; exact (toSemi K).one_mul _
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
  · cases hv : validB n y with
    | true => rw [count_y n (e12 Z b) (det_e12 Z b) y hv (toSemi K)]; exact (toSemi K).one_mul _
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
  · obtain ⟨g1, hg1, e1⟩ := rel_of_rB (det_e12 Z b) hr
    have hu := unipotent_of (and_l hr) (and_l (and_r hr)) b hg1 e1
    rw [and_l hr, and_l (and_r hr), e1, actC_mul, hu, hfT]

end LibTlatTinv

#print axioms LibTlatTinv.pos_cast_ne_neg
#print axioms LibTlatTinv.unit_pos
#print axioms LibTlatTinv.unipotent_of
#print axioms LibTlatTinv.tlat_Tinv
