/-
  ym/R2a7Asm7 — T45, G56e-4b5 [T1] (R2a-7): the Boole-7 step with an absolute remainder bound (R2aBoole.boole7,
  R2aHead.head7, R2aBoole.alt_abs), in the 1000-scaled form used by the end bound R2a7EndB:
      t7   m odd, St ≤ start(G), En ≤ 1000·end(G), |Δ⁸G_i| ≤ b_i, Σ_{i<m} b_i ≤ Rm  ⇒
           1000·St + En − 1000·Rm ≤ 128000·Alt_m(ΔG)
  (start(G) = Σ_e CH_e·G_e, end(G) = Σ_e CH_e·G_{m+e}, CH = [−127, 247, −219, 163, −93, 37, −9, 1]).
  Lean 4 core only, no axioms.
-/
import ym.R2aBoole
import ym.R2aHead
import ym.N0Close
import ym.ConeGap
import ym.BDom
import ym.PolyMono
import ym.RingZ

namespace R2a7Asm7

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- start(G) = Σ_e CH_e·G_e -/
def start (G : Nat → R) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.neg (cN K 127)) (G 0)) (K.mul (cN K 247) (G (0 + 1)))) (K.mul (K.neg (cN K 219)) (G (0 + 1 + 1)))) (K.mul (cN K 163) (G (0 + 1 + 1 + 1)))) (K.mul (K.neg (cN K 93)) (G (0 + 1 + 1 + 1 + 1)))) (K.mul (cN K 37) (G (0 + 1 + 1 + 1 + 1 + 1)))) (K.mul (K.neg (cN K 9)) (G (0 + 1 + 1 + 1 + 1 + 1 + 1)))) (K.mul (cN K 1) (G (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1))))

/-- end(G) = Σ_e CH_e·G_{m+e} -/
def endS (G : Nat → R) (m : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.neg (cN K 127)) (G m)) (K.mul (cN K 247) (G (m + 1)))) (K.mul (K.neg (cN K 219)) (G (m + 1 + 1)))) (K.mul (cN K 163) (G (m + 1 + 1 + 1)))) (K.mul (K.neg (cN K 93)) (G (m + 1 + 1 + 1 + 1)))) (K.mul (cN K 37) (G (m + 1 + 1 + 1 + 1 + 1)))) (K.mul (K.neg (cN K 9)) (G (m + 1 + 1 + 1 + 1 + 1 + 1)))) (K.mul (cN K 1) (G (m + 1 + 1 + 1 + 1 + 1 + 1 + 1))))

theorem two7 : BooleAlt.two K 7 = cN K 128 := by
  rw [show BooleAlt.two K 7 = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) from rfl]
  unfold SU2Char.cN; ring_z

set_option maxHeartbeats 0 in
theorem t7 (h1 : O.le K.zero K.one) (G b : Nat → R) (m : Nat) (hs : AltSplit.sgn K m = K.neg K.one) (St En Rm : R)
    (hS : O.le St (start K G)) (hE : O.le En (K.mul (cN K 1000) (endS K G m)))
    (hb : ∀ i, O.le (K.neg (b i)) (BooleAlt.dltK K G 8 i) ∧ O.le (BooleAlt.dltK K G 8 i) (b i))
    (hR : O.le (QBinom.sumN K b m) Rm) :
    O.le (K.add (K.add (K.mul (cN K 1000) St) En) (K.neg (K.mul (cN K 1000) Rm)))
      (K.mul (cN K 128000) (BooleAlt.alt K (BooleAlt.dlt K G) m)) := by
  have bo := R2aBoole.boole7 K G m
  rw [R2aHead.head7 K G m hs, two7 K] at bo
  have hA := (R2aBoole.alt_abs K O _ b hb m).2
  have e128 : K.mul (cN K 128000) (BooleAlt.alt K (BooleAlt.dlt K G) m)
      = K.mul (cN K 1000) (K.mul (cN K 128) (BooleAlt.alt K (BooleAlt.dlt K G) m)) := by
    generalize BooleAlt.alt K (BooleAlt.dlt K G) m = a
    unfold SU2Char.cN; ring_z
  rw [e128, bo]
  change O.le _ (K.mul (cN K 1000) (K.add (K.add (start K G) (endS K G m)) (K.neg (BooleAlt.alt K (BooleAlt.dltK K G 8) m))))
  generalize start K G = s at hS ⊢
  generalize endS K G m = e at hE ⊢
  generalize BooleAlt.alt K (BooleAlt.dltK K G 8) m = r at hA ⊢
  generalize QBinom.sumN K b m = sb at hA hR
  have r1 := O.le_trans _ _ _ hA hR
  have t1 := PolyMono.mul_le_left K O (cN K 1000) _ _ (BDom.cnn K O h1 1000) hS
  have t3 := PolyMono.mul_le_left K O (cN K 1000) _ _ (BDom.cnn K O h1 1000) r1
  have k := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 hE) (ConeGap.neg_le K O _ _ t3)
  exact O.le_trans _ _ _ k (N0Close.le_eq K O _ _ (by lib_ring))

end R2a7Asm7

#print axioms R2a7Asm7.two7
#print axioms R2a7Asm7.t7
