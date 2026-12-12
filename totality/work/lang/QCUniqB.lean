/-
  lang/QCUniqB — T51 / G4 (b1) at all n, (sw4) uniqueness (ii) with an arbitrary Bezout pair: **if w lies in two
  j-stable HNF lattices (g, c, m) and (g, c′, m) and its coordinates (x, y) in the first satisfy x A + u Bz = 1
  (u = −x̄ c + ȳ m), then c′ ≡ c (mod m)**.  The value-2n case gets the Bezout pair from lang/Coprime2 (n odd).
  Same steps as lang/QCUniq with the Bezout relation as a hypothesis.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QCUniq

namespace QCUniqB

open Euc11 (en nrm)
open HermRed (ml cj)
open HermChange (Hi add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

/-- **c′ ≡ c (mod m) for two HNF lattices with the same g, m containing w (any Bezout pair x A + u Bz = 1 in the first).** -/
theorem c_unique_b (g c c' x y x' y' A Bz : Int × Int) (m t t' : Int)
    (hb : (𝕆).add ((𝕆).mul x A) ((𝕆).mul (QSplit.u x y c m) Bz) = (𝕆).one)
    (ht : en c + 1 = m * t) (ht' : en c' + 1 = m * t')
    (hg : en g ≠ 0)
    (e1 : ml x g = ml x' g)
    (e2 : add (ml x (HnfUnimod.neg (ml (cj c) (cj g)))) (ml y (ml (m, 0) (cj g)))
      = add (ml x' (HnfUnimod.neg (ml (cj c') (cj g)))) (ml y' (ml (m, 0) (cj g)))) :
    ∃ W : Int × Int, add c' (HnfUnimod.neg c) = ml (m, 0) W := by
  -- x′ = x
  have hx : x' = x := by
    rw [JStabAsm.ml_eq x g, JStabAsm.ml_eq x' g] at e1
    apply QCUniq.cancel g x' x hg
    calc (𝕆).mul g x' = (𝕆).mul x' g := by lib_ring
      _ = (𝕆).mul x g := e1.symm
      _ = (𝕆).mul g x := by lib_ring
  rw [hx] at e2
  -- w̄₂: g u = g u′, so u = u′
  have m2 : ml g (QSplit.u x y c m) = ml g (QSplit.u x y' c' m) := by
    rw [← QMem.conj_w2, ← QMem.conj_w2, e2]
  rw [JStabAsm.ml_eq g (QSplit.u x y c m), JStabAsm.ml_eq g (QSplit.u x y' c' m)] at m2
  have uu := QCUniq.cancel g _ _ hg m2
  unfold QSplit.u at uu
  rw [JStabAsm.ml_eq (cj x) c, JStabAsm.ml_eq (cj y) (m, 0), JStabAsm.ml_eq (cj x) c',
    JStabAsm.ml_eq (cj y') (m, 0)] at uu
  have h1b := QCUniq.diff_rel (cj x) c c' (cj y) (cj y') (m, 0) uu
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
  have hcg : en (cj g) ≠ 0 := by rw [QCUniq.en_cj]; exact hg
  have h1 := QCUniq.diff_rel x (cj c) (cj c') y y' (m, 0) (QCUniq.cancel (cj g) _ _ hcg e2r)
  -- Bezout
  have hb1 := hb
  unfold QSplit.u at hb1
  rw [JStabAsm.ml_eq (cj x) c, JStabAsm.ml_eq (cj y) (m, 0)] at hb1
  have hb2 : (𝕆).add ((𝕆).mul x A)
      ((𝕆).mul ((𝕆).add ((𝕆).neg ((𝕆).mul (cj x) c)) ((𝕆).mul (cj y) (m, 0))) Bz) = (𝕆).one := hb1
  have k := QCAlg.c_eq x (cj x) Bz (cj y) c (cj c) c' (cj c') A (m, 0)
    _ _ (t, 0) (t', 0) hb2 h1 h1b (QCUniq.norm_rel c m t ht) (QCUniq.norm_rel c' m t' ht')
  exact ⟨_, k.trans (JStabAsm.ml_eq _ _).symm⟩

end QCUniqB

#print axioms QCUniqB.c_unique_b
