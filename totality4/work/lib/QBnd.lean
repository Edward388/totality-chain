/-
  lib/QBnd.lean — T46 shared library: two-sided bounds and geometric domination over the rationals
  (lib/ORingBnd, lib/ORingGeo at YMChain.ORing ratO), with computational certificates (lib/LDLCheck.nnQ).
    q01           0 ≤ 1 in ratO
    qle_check     nnQ (b − a) = true  ⇒  a ≤ b
    qbnd_check    nnQ (a + α) = true, nnQ (α − a) = true  ⇒  Bnd α a
    qbnd_add, qbnd_mul   sums and products of rational two-sided bounds
    qgeo_dom      |x_k| ≤ c r^k, c ≥ 0, 0 ≤ r ≤ 1  ⇒  |(1 − r) Σ_(k<n) x_k| ≤ c   (rationals)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingGeo
import lib.LDLCheck

namespace LibQBnd
open DetChain YMChain LibRat LibPosORing LibRatORing LibORingBnd LibORingGeo LibLDLCheck

theorem q01 : ratO.le ratR.zero ratR.one := nnQ_sound ratR.one rfl

theorem qle_check (a b : Q) (h : nnQ (ratR.add b (ratR.neg a)) = true) : ratO.le a b := by
  have h0 := ratO.add_le_add _ _ _ _ (nnQ_sound _ h) (ratO.le_refl a)
  exact le_congr ratR ratO (by lib_ring) (by lib_ring) h0

theorem qbnd_check (α a : Q) (h1 : nnQ (ratR.add a α) = true) (h2 : nnQ (ratR.add α (ratR.neg a)) = true) :
    Bnd ratR ratO α a :=
  ⟨qle_check _ _ (by rw [show ratR.add a (ratR.neg (ratR.neg α)) = ratR.add a α from by lib_ring]; exact h1),
   qle_check _ _ h2⟩

theorem qbnd_add {α β a b : Q} (ha : Bnd ratR ratO α a) (hb : Bnd ratR ratO β b) :
    Bnd ratR ratO (ratR.add α β) (ratR.add a b) := bnd_add ratR ratO ha hb

theorem qbnd_mul {α β a b : Q} (ha : Bnd ratR ratO α a) (hb : Bnd ratR ratO β b) :
    Bnd ratR ratO (ratR.mul α β) (ratR.mul a b) := bnd_mul ratR ratO ha hb

/-- **Geometric domination over the rationals.** -/
theorem qgeo_dom (c r : Q) (x : Nat → Q) (hc : ratO.le ratR.zero c) (h0 : ratO.le ratR.zero r) (h1 : ratO.le r ratR.one)
    (h : ∀ k, Bnd ratR ratO (ratR.mul c (LibRing.pw ratR r k)) (x k)) (n : Nat) :
    Bnd ratR ratO c (ratR.mul (ratR.add ratR.one (ratR.neg r)) (sN ratR x n)) :=
  geo_dom ratR ratO c r x hc h0 h1 q01 h n
/-- A computational example (mkQ n d = n/(d+1)): |1/2 − 1/3| ≤ 1/6, checked by evaluation. -/
theorem ex_bnd : Bnd ratR ratO (mkQ 1 5) (ratR.add (mkQ 1 1) (ratR.neg (mkQ 1 2))) := qbnd_check _ _ rfl rfl
end LibQBnd

#print axioms LibQBnd.q01
#print axioms LibQBnd.qle_check
#print axioms LibQBnd.qbnd_check
#print axioms LibQBnd.qbnd_add
#print axioms LibQBnd.qbnd_mul
#print axioms LibQBnd.qgeo_dom
#print axioms LibQBnd.ex_bnd
