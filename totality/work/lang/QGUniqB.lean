/-
  lang/QGUniqB — T51 / G4 (b1) at all n, (sw4) uniqueness (i) with any Bezout pairs: **if w lies in two j-stable HNF
  lattices (g, c, m) and (g′, c′, m′) with coordinates (x, y), (x′, y′), and x A + u B = 1, x′ A′ + u′ B′ = 1
  (u = −x̄ c + ȳ m as in lang/QSplit), then g′ = ±g**.  Same proof as lang/QGUniq (value 1, Bezout from lang/QBezout);
  for value 2 with n odd the Bezout pair comes from lang/Coprime2.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QBezout
import lang.QMem
import lang.QUniqG
import lang.QUnit
import lang.JStabAsm
import lib.RingTac
import lib.IntRing

namespace QGUniqB

open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem g_unique_b (g c g' c' x y x' y' A B A' B' : Int × Int) (m m' : Int)
    (b : (𝕆).add ((𝕆).mul x A) ((𝕆).mul (QSplit.u x y c m) B) = (𝕆).one)
    (b' : (𝕆).add ((𝕆).mul x' A') ((𝕆).mul (QSplit.u x' y' c' m') B') = (𝕆).one)
    (hg : en g ≠ 0)
    (e1 : ml x g = ml x' g')
    (e2 : add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (m, 0) (cj g)))
      = add (ml x' (HnfUnimod.neg (ml (cj c') (cj g')))) (ml y' (ml (m', 0) (cj g')))) :
    g' = g ∨ g' = HnfUnimod.neg g := by
  have m2 : ml g (QSplit.u x y c m) = ml g' (QSplit.u x' y' c' m') := by
    rw [← QMem.conj_w2, ← QMem.conj_w2, e2]
  have h1 : (𝕆).mul x g = (𝕆).mul x' g' := by
    rw [← JStabAsm.ml_eq, ← JStabAsm.ml_eq]; exact e1
  have h2 : (𝕆).mul g (QSplit.u x y c m) = (𝕆).mul g' (QSplit.u x' y' c' m') := by
    rw [← JStabAsm.ml_eq, ← JStabAsm.ml_eq]; exact m2
  have d1 := QUniqG.divides x (QSplit.u x y c m) g x' (QSplit.u x' y' c' m') A' B' g' b' h1 h2
  have d2 := QUniqG.divides x' (QSplit.u x' y' c' m') g' x (QSplit.u x y c m) A B g b h1.symm h2.symm
  rcases QUnit.unit_of_mutual g g' _ _ hg d1 d2 with he | he
  · rw [he] at d1
    exact Or.inl (d1.trans (show (𝕆).mul g (𝕆).one = g by lib_ring))
  · rw [he] at d1
    exact Or.inr (d1.trans (show (𝕆).mul g ((𝕆).neg (𝕆).one) = (𝕆).neg g by lib_ring))

end QGUniqB

#print axioms QGUniqB.g_unique_b
