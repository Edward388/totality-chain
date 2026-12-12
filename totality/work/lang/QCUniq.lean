/-
  lang/QCUniq — T51 / G4 (b1) at all n, (sw4) uniqueness (ii) assembled: **if a vector w lies in two j-stable HNF
  lattices (g, c, m, t) and (g, c′, m, t′) with the same g and m, and its coordinates (x, y) in the first have Q-value 1,
  then c′ ≡ c (mod m)** (cancel g in w₁ and in w̄₂ = g u (lang/QMem), cancel ḡ in w₂, then lang/QCAlg with the Bezout
  relation of lang/QBezout).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.QCAlg
import lang.QBezout
import lang.QMem
import lang.QUnit
import lang.JStabAsm
import lib.RingTac
import lib.IntRing

namespace QCUniq

open Euc11 (en nrm)
open HermRed (ml cj)
open HermChange (Hi add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

/-- **Cancellation in O: g a = g b with N g ≠ 0 gives a = b.** -/
theorem cancel (g a b : Int × Int) (hg : en g ≠ 0) (h : (𝕆).mul g a = (𝕆).mul g b) : a = b := by
  have z : (𝕆).mul g ((𝕆).add a ((𝕆).neg b)) = (𝕆).zero :=
    calc (𝕆).mul g ((𝕆).add a ((𝕆).neg b))
        = (𝕆).add ((𝕆).mul g a) ((𝕆).neg ((𝕆).mul g b)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul g b) ((𝕆).neg ((𝕆).mul g b)) := by rw [h]
      _ = (𝕆).zero := by lib_ring
  have n0 := congrArg en z
  rw [QUnit.en_mul] at n0
  have n1 : en ((𝕆).add a ((𝕆).neg b)) = 0 := by
    cases LibInt.int_noZD _ _ n0 with
    | inl h => exact absurd h hg
    | inr h => exact h
  have w0 : (𝕆).add a ((𝕆).neg b) = (𝕆).zero :=
    Euc11.nrm_zero _ (Int.ofNat.inj ((Euc11.nrm_cast _).trans n1))
  calc a = (𝕆).add ((𝕆).add a ((𝕆).neg b)) b := by lib_ring
    _ = (𝕆).add (𝕆).zero b := by rw [w0]
    _ = b := by lib_ring

theorem en_cj (z : Int × Int) : en (cj z) = en z := Euc11.en_cj z

/-- **From N c + 1 = m t: c c̄ + 1 = m t in O.** -/
theorem norm_rel (c : Int × Int) (m t : Int) (ht : en c + 1 = m * t) :
    (𝕆).add ((𝕆).mul c (cj c)) (𝕆).one = (𝕆).mul (m, 0) (t, 0) := by
  have k : (𝕆).mul c (cj c) = (en c, 0) := Euc11.mul_cj c
  rw [k]
  exact Prod.ext (show en c + 1 = m * t + -((0 * 0 + 0 * 0) + 0 * 0) by rw [ht]; lib_int)
    (show (0 : Int) + 0 = (m * 0 + 0 * t) + 0 * 0 by lib_int)

/-- **Difference relation: if −x d + y M = −x d′ + y′ M then x (d′ − d) = M (y′ − y).** -/
theorem diff_rel (x d d' y y' M : Int × Int)
    (h : (𝕆).add ((𝕆).neg ((𝕆).mul x d)) ((𝕆).mul y M) = (𝕆).add ((𝕆).neg ((𝕆).mul x d')) ((𝕆).mul y' M)) :
    (𝕆).mul x ((𝕆).add d' ((𝕆).neg d)) = (𝕆).mul M ((𝕆).add y' ((𝕆).neg y)) :=
  calc (𝕆).mul x ((𝕆).add d' ((𝕆).neg d))
      = (𝕆).add ((𝕆).add ((𝕆).add ((𝕆).neg ((𝕆).mul x d)) ((𝕆).mul y M))
          ((𝕆).neg ((𝕆).add ((𝕆).neg ((𝕆).mul x d')) ((𝕆).mul y' M))))
          ((𝕆).mul M ((𝕆).add y' ((𝕆).neg y))) := by lib_ring
    _ = (𝕆).add ((𝕆).add ((𝕆).add ((𝕆).neg ((𝕆).mul x d')) ((𝕆).mul y' M))
          ((𝕆).neg ((𝕆).add ((𝕆).neg ((𝕆).mul x d')) ((𝕆).mul y' M))))
          ((𝕆).mul M ((𝕆).add y' ((𝕆).neg y))) := by rw [h]
    _ = (𝕆).mul M ((𝕆).add y' ((𝕆).neg y)) := by lib_ring

/-- **c′ ≡ c (mod m) for two HNF lattices with the same g, m containing w (Q-value 1 in the first).** -/
theorem c_unique (g c c' x y x' y' : Int × Int) (m t t' : Int)
    (hq : Hi t (HnfUnimod.neg c) m x y = 1)
    (ht : en c + 1 = m * t) (ht' : en c' + 1 = m * t')
    (hg : en g ≠ 0)
    (e1 : ml x g = ml x' g)
    (e2 : add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (m, 0) (cj g)))
      = add (ml x' (HnfUnimod.neg (ml (cj c') (cj g)))) (ml y' (ml (m, 0) (cj g)))) :
    ∃ W : Int × Int, add c' (HnfUnimod.neg c) = ml (m, 0) W := by
  -- x′ = x
  have hx : x' = x := by
    rw [JStabAsm.ml_eq x g, JStabAsm.ml_eq x' g] at e1
    apply cancel g x' x hg
    calc (𝕆).mul g x' = (𝕆).mul x' g := by lib_ring
      _ = (𝕆).mul x g := e1.symm
      _ = (𝕆).mul g x := by lib_ring
  rw [hx] at e2
  -- w̄₂: g u = g u′, so u = u′
  have m2 : ml g (QSplit.u x y c m) = ml g (QSplit.u x y' c' m) := by
    rw [← QMem.conj_w2, ← QMem.conj_w2, e2]
  rw [JStabAsm.ml_eq g (QSplit.u x y c m), JStabAsm.ml_eq g (QSplit.u x y' c' m)] at m2
  have uu := cancel g _ _ hg m2
  unfold QSplit.u at uu
  rw [JStabAsm.ml_eq (cj x) c, JStabAsm.ml_eq (cj y) (m, 0), JStabAsm.ml_eq (cj x) c',
    JStabAsm.ml_eq (cj y') (m, 0)] at uu
  have h1b := diff_rel (cj x) c c' (cj y) (cj y') (m, 0) uu
  -- w₂: cancel ḡ
  rw [JStabAsm.ml_eq (cj c) (cj g), JStabAsm.ml_eq (cj c') (cj g), JStabAsm.ml_eq (m, 0) (cj g)] at e2
  rw [JStabAsm.ml_eq x (HnfUnimod.neg ((𝕆).mul (cj c) (cj g))), JStabAsm.ml_eq y ((𝕆).mul (m, 0) (cj g)),
    JStabAsm.ml_eq x (HnfUnimod.neg ((𝕆).mul (cj c') (cj g))), JStabAsm.ml_eq y' ((𝕆).mul (m, 0) (cj g))] at e2
  have e2r : (𝕆).mul (cj g) ((𝕆).add ((𝕆).neg ((𝕆).mul x (cj c))) ((𝕆).mul y (m, 0)))
      = (𝕆).mul (cj g) ((𝕆).add ((𝕆).neg ((𝕆).mul x (cj c'))) ((𝕆).mul y' (m, 0))) :=
    calc (𝕆).mul (cj g) ((𝕆).add ((𝕆).neg ((𝕆).mul x (cj c))) ((𝕆).mul y (m, 0)))
        = (𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g)))) ((𝕆).mul y ((𝕆).mul (m, 0) (cj g))) := by lib_ring
      _ = (𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c') (cj g)))) ((𝕆).mul y' ((𝕆).mul (m, 0) (cj g))) := e2
      _ = (𝕆).mul (cj g) ((𝕆).add ((𝕆).neg ((𝕆).mul x (cj c'))) ((𝕆).mul y' (m, 0))) := by lib_ring
  have hcg : en (cj g) ≠ 0 := by rw [en_cj]; exact hg
  have h1 := diff_rel x (cj c) (cj c') y y' (m, 0) (cancel (cj g) _ _ hcg e2r)
  -- Bezout
  have hb0 := QBezout.bez1 x y c m t hq
  unfold QSplit.u at hb0
  rw [JStabAsm.ml_eq x (cj (QBezout.A x y c t)), JStabAsm.ml_eq (cj x) c, JStabAsm.ml_eq (cj y) (m, 0)] at hb0
  rw [JStabAsm.ml_eq (add (HnfUnimod.neg ((𝕆).mul (cj x) c)) ((𝕆).mul (cj y) (m, 0))) y] at hb0
  have hb : (𝕆).add ((𝕆).mul x (cj (QBezout.A x y c t)))
      ((𝕆).mul ((𝕆).add ((𝕆).neg ((𝕆).mul (cj x) c)) ((𝕆).mul (cj y) (m, 0))) y) = (𝕆).one := hb0
  have k := QCAlg.c_eq x (cj x) y (cj y) c (cj c) c' (cj c') (cj (QBezout.A x y c t)) (m, 0)
    _ _ (t, 0) (t', 0) hb h1 h1b (norm_rel c m t ht) (norm_rel c' m t' ht')
  exact ⟨_, k.trans (JStabAsm.ml_eq _ _).symm⟩

end QCUniq

#print axioms QCUniq.cancel
#print axioms QCUniq.en_cj
#print axioms QCUniq.norm_rel
#print axioms QCUniq.diff_rel
#print axioms QCUniq.c_unique
