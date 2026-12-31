/-
  ym/BoxGau — T45, CL1-b3 (Band0, region of BandP, step 47m-15cc): **the Gaussian grid sum of the form of the action of a box against that of the box doubled in time**.
    kc_1     24 ≥ 1
    gau      the forms FF of ym/GridBox for the two boxes have pivot data E and E₂, and there are a step h, as small as wanted, and a length X such that for every grid
             which covers [−X, X]
                 Ka² P² ≤ (2 N² q₁) (Kb (Kb + Ka) q₁) N R,     q₁ = 24 + μ,
             P the sum of the Gaussian weight of E, for any shifts, and R that of E₂, if the grid covers the support of the variables of E₂
  No hypothesis on the pivots is left.  The constants contain the volume, through Kb.  The twist in time is 1.  That the action of the lattice is close to these weights on
  the whole grid is not shown here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxTwo
import ym.CellThree
import ym.PivRan

namespace BoxGau

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open TreeMass HalfOb TreeAll AxOne GridBox BoxTwo
open PivAdd (PD)
open PivFun (Is)
open NumSys (nj)
open BoxAt (u1)
open CellDbl (pvs)
open PivGau (Vn JJ)
open PivGrid (J1 Wi)
open PivRan (Kc ran)

theorem kc_1 : ratO.le ratR.one Kc := by
  have o := RootLow.o1
  have t0 : ratO.le ratR.zero OpHodge.t2 := nn_add ratR ratO _ _ o o
  have k : ratO.le ratR.zero (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) OpHodge.t2) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) t0
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ k t0) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ t0 t0) (nn_add ratR ratO _ _ t0 o))) ?_
  unfold Kc OpHodge.t2
  lib_ring

/-- **the two boxes** -/
theorem gau (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hn : nj i 1 = n + n) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (hμ' : Pos ratR ratO μ') (hle : ratO.le μ' μ) (c0 : ratO.le ratR.zero c)
    (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Trs i (j + 1)) (T2 : Trs (i + 1) (j + 1)) (S : Sg T) (S2 : Sg T2) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (k0 : ratO.le ratR.zero (Ka p μ)) (C0 : ratO.le ratR.zero (Kb p T2.v μ c))
    (R : Q) (Rp : Pos ratR ratO R) (io : Q) (i0 : ratO.le ratR.zero io) (hio : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat) (hh : Q) (ph : Pos ratR ratO hh) :
    ∃ (E : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E (FF S u1 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ∃ h X, Pos ratR ratO h ∧ ratO.le h hh ∧ ratO.le ratR.zero X ∧ ∀ (e : Q) (N : Nat), ratO.le e (ratR.neg X) → ratO.le X (ratR.add e (ratR.mul (cN ratR N) h)) →
        ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
          (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) e) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR N) h)))) →
          ratO.le (ratR.mul (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (JJ (J1 N) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 N) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) a (T.b + S.b)))))
            (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) (ratR.add Kc μ))) (ratR.mul (ratR.mul (Kb p T2.v μ c) (ratR.add (Kb p T2.v μ c) (Ka p μ))) (ratR.add Kc μ)))
              (ratR.mul (cN ratR N) (JJ (J1 N) (T2.b + S2.b) (Wi io M h e (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b))))) := by
  have c1 := ScalDbl.c_1
  obtain ⟨E, E2, x1, y1, z⟩ := BoxTwo.twice i j p g n hH hT hn w1 w2 w3 h1 h2 h3 μ μ' c hμ hμ' c0 hc T T2 S S2 hm k0 C0
  refine ⟨E, E2, x1, y1, ?_⟩
  have r1 := ran S u1 w1 w2 w3 c1 h1 h2 h3 μ hμ.1 E x1
  have r2 := ran S2 u1 w1 w2 w3 c1 h1 h2 h3 μ' hμ'.1 E2 y1
  have q1 : ratO.le (ratR.add Kc μ') (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hle) (by
    generalize Kc = k
    lib_ring)
  have o1' : ratO.le ratR.one (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ kc_1) hμ.1) (by
    generalize Kc = k
    lib_ring)
  have q01 : ratO.le μ' (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hle) PivRan.kc_nn) (by
    generalize Kc = k
    lib_ring)
  exact CellThree.cell R Rp io i0 hio M (T.b + S.b) (T2.b + S2.b) (count S S2) E E2 x1.1 y1.1 μ' (ratR.add Kc μ) hμ' q01 o1'
    (fun k hk => ⟨ratO.le_trans _ _ _ hle (r1 k hk).1, (r1 k hk).2⟩) (fun k hk => ⟨(r2 k hk).1, ratO.le_trans _ _ _ (r2 k hk).2 q1⟩)
    (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (Kb p T2.v μ c) (ratR.add (Kb p T2.v μ c) (Ka p μ))) (ratO.mul_nonneg _ _ C0 (nn_add ratR ratO _ _ C0 k0)) z hh ph

end BoxGau
#print axioms BoxGau.kc_1
#print axioms BoxGau.gau
