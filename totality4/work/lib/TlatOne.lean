/-
  lib/TlatOne.lean — T46 shared library: T_1 is the identity on functions of lattice bases, and the case k = 1 of the
  recursion: T_p T_p f = T_(p²) f + p · f(p ·).
    valid_zero    the only Hecke representative of determinant 1 is (1, 0, 1)
    tlat_one      Tlat 0 f ω = f ω
    hecke_pp_one  p prime: T_p (T_p f)(ω) = T_(p²) f (ω) + Σ_{b<p} f(p ω)        (f invariant under the T^b)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPs
import lib.PrimePowDiv

namespace LibTlatOne
open DetChain LibRing LibSum LibSemi LibLegSum LibHeckeBox LibHeckeSum LibHeckeLattice LibHeckePPs

theorem eq_one_of_mul {A D : Nat} (h : A * D = 0 + 1) : A = 1 := by
  cases A with
  | zero => exact Nat.noConfusion ((Nat.zero_mul D).symm.trans h)
  | succ a =>
    cases a with
    | zero => rfl
    | succ a =>
      have hD : 0 < D := pos_r h
      have : a + 1 + 1 ≤ 1 := by
        have := Nat.le_mul_of_pos_right (a + 1 + 1) hD
        rw [h] at this; exact this
      exact absurd this (Nat.not_succ_le_self 1 |> fun h' => fun h'' => h' (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le a))) h''))

theorem valid_zero (x : Tri) (h : validB 0 x = true) : x = (1, 0, 1) := by
  obtain ⟨A, B, D⟩ := x
  obtain ⟨hAD, hB⟩ := valid_spec h
  dsimp only at hAD hB
  have eA := eq_one_of_mul hAD
  subst eA
  have eD : D = 1 := (Nat.one_mul D).symm.trans hAD
  subst eD
  have eB : B = 0 := by
    cases B with
    | zero => rfl
    | succ b => exact absurd hB (fun h' => Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ h'))
  subst eB; rfl

variable {R : Type} (K : CSemi R)

theorem sum_zero_det (φ : Tri → R) :
    sum K (fun x => K.mul (indK K (validB 0 x)) (φ x)) (box 2) = φ (1, 0, 1) := by
  have e : φ (1, 0, 1) = sum K φ [(1, 0, 1)] := (add_zero' K _).symm
  rw [e]
  refine LibRelSumW.rel_sum_mem K (fun x e => decide (x = e)) (box 2) [(1, 0, 1)] _ _ (fun x => ?_) (fun e he => ?_)
    (fun x e he h => ?_)
  · cases hv : validB 0 x with
    | false => show K.mul _ (K.mul K.zero _) = K.mul K.zero _; rw [K.zero_mul, mul_zero' K]
    | true =>
      rw [valid_zero x hv]
      show K.mul (K.add (indK K (decide (((1 : Nat), (0 : Nat), (1 : Nat)) = (1, 0, 1)))) K.zero) _ = _
      rw [decide_eq_true rfl, add_zero' K]; exact K.one_mul _
  · cases he with
    | head => exact onehot_box K 2 1 0 1 (Nat.lt_succ_self 1) (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.lt_succ_self 1)
    | tail _ hm => nomatch hm
  · rw [of_decide_eq_true h]
    cases he with
    | head => show K.mul K.one _ = _; exact K.one_mul _
    | tail _ hm => nomatch hm

section
variable {V : Type} (Kr : CRing V)

theorem actC_one (ω : V × V) : actC Kr (Ut (1, 0, 1)) ω = ω := by
  refine Prod.ext ?_ ?_
  · show Kr.add (Kr.mul (castZ Kr ((1 : Nat) : Int)) ω.1) (Kr.mul (castZ Kr ((0 : Nat) : Int)) ω.2) = ω.1
    rw [show castZ Kr ((1 : Nat) : Int) = Kr.one from castZ_one' Kr, show castZ Kr ((0 : Nat) : Int) = Kr.zero from rfl]
    lib_ring
  · show Kr.add (Kr.mul (castZ Kr LibSL2Z.Z.zero) ω.1) (Kr.mul (castZ Kr ((1 : Nat) : Int)) ω.2) = ω.2
    rw [show castZ Kr ((1 : Nat) : Int) = Kr.one from castZ_one' Kr, show castZ Kr LibSL2Z.Z.zero = Kr.zero from rfl]
    lib_ring

/-- **T_1 is the identity.** -/
theorem tlat_one (f : V × V → V) (ω : V × V) : Tlat Kr 0 f ω = f ω := by
  show sum (toSemi Kr) (fun x => (toSemi Kr).mul (indK (toSemi Kr) (validB 0 x)) (f (actC Kr (Ut x) ω))) (box 2) = f ω
  rw [sum_zero_det (toSemi Kr) (fun x => f (actC Kr (Ut x) ω)), actC_one]

/-- **T_p T_p = T_(p²) + p · (f ∘ p).** -/
theorem hecke_pp_one (q N' : Nat) (hp : LibPrimePow.Prime (q + 2)) (hN : (q + 2) * (q + 2) = N' + 1)
    (f : V × V → V) (hfT : ∀ b ω, f (actC Kr (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω) (ω : V × V) :
    Tlat Kr (q + 1) (fun w => Tlat Kr (q + 1) f w) ω
      = Kr.add (Tlat Kr N' f ω) (sum (toSemi Kr) (fun _ => f (scl Kr (castZ Kr ((q + 2 : Nat) : Int)) ω)) (rng (q + 2))) := by
  rw [hecke_pp_std Kr q 0 (q + 1) N' (Nat.mul_one _) hN (LibPrimePowDiv.prime_of hp)
    (LibPrimePowDiv.hpp_pow hp 2 N' (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact hN)) f hfT ω]
  exact congrArg (Kr.add _) (sum_ext (toSemi Kr) _ _ (fun _ => tlat_one Kr _ ω) _)
end

end LibTlatOne

#print axioms LibTlatOne.eq_one_of_mul
#print axioms LibTlatOne.valid_zero
#print axioms LibTlatOne.sum_zero_det
#print axioms LibTlatOne.actC_one
#print axioms LibTlatOne.tlat_one
#print axioms LibTlatOne.hecke_pp_one
