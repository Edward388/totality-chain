/-
  lang/QGUniq — T51 / G4 (b1) at all n, (sw4) uniqueness (i) assembled: **if a vector w lies in two j-stable HNF lattices
  (g, c, m, t) and (g′, c′, m′, t′) with Q-values 1 (H₁(w) = n in both), then g′ = ±g**
  (lang/QBezout, lang/QMem, lang/QUniqG twice, lang/QUnit).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QBezout
import lang.QMem
import lang.QUniqG
import lang.QUnit
import lang.JStabAsm
import lib.RingTac
import lib.IntRing

namespace QGUniq

open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem to_ring (x a u y : Int × Int) (h : add (ml x a) (ml u y) = (1, 0)) :
    (𝕆).add ((𝕆).mul x a) ((𝕆).mul u y) = (𝕆).one := by
  rw [JStabAsm.ml_eq, JStabAsm.ml_eq] at h
  exact h

theorem g_unique (g c g' c' x y x' y' : Int × Int) (m t m' t' : Int)
    (hq : Hi t (HnfUnimod.neg c) m x y = 1) (hq' : Hi t' (HnfUnimod.neg c') m' x' y' = 1)
    (hg : en g ≠ 0)
    (e1 : ml x g = ml x' g')
    (e2 : add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (m, 0) (cj g)))
      = add (ml x' (HnfUnimod.neg (ml (cj c') (cj g')))) (ml y' (ml (m', 0) (cj g')))) :
    g' = g ∨ g' = HnfUnimod.neg g := by
  have b := to_ring _ _ _ _ (QBezout.bez1 x y c m t hq)
  have b' := to_ring _ _ _ _ (QBezout.bez1 x' y' c' m' t' hq')
  have m2 : ml g (QSplit.u x y c m) = ml g' (QSplit.u x' y' c' m') := by
    rw [← QMem.conj_w2, ← QMem.conj_w2, e2]
  have h1 : (𝕆).mul x g = (𝕆).mul x' g' := by
    rw [← JStabAsm.ml_eq, ← JStabAsm.ml_eq]; exact e1
  have h2 : (𝕆).mul g (QSplit.u x y c m) = (𝕆).mul g' (QSplit.u x' y' c' m') := by
    rw [← JStabAsm.ml_eq, ← JStabAsm.ml_eq]; exact m2
  have d1 := QUniqG.divides x (QSplit.u x y c m) g x' (QSplit.u x' y' c' m') (cj (QBezout.A x' y' c' t')) y' g' b' h1 h2
  have d2 := QUniqG.divides x' (QSplit.u x' y' c' m') g' x (QSplit.u x y c m) (cj (QBezout.A x y c t)) y g b h1.symm h2.symm
  rcases QUnit.unit_of_mutual g g' _ _ hg d1 d2 with he | he
  · rw [he] at d1
    exact Or.inl (d1.trans (show (𝕆).mul g (𝕆).one = g by lib_ring))
  · rw [he] at d1
    exact Or.inr (d1.trans (show (𝕆).mul g ((𝕆).neg (𝕆).one) = (𝕆).neg g by lib_ring))

end QGUniq

#print axioms QGUniq.to_ring
#print axioms QGUniq.g_unique
