/-
  ym/GapBothBoxJ — T45, G33: Z⁴, flow started in Cone(2⁻⁸): after j Migdal steps the SAME weight has the box-order
  infinite-volume Cauchy estimate and clustering, k = 5, clustering exponent ad = 6 + 16j (decay 2^{-(7+16j)});
  hr1 from R7.r7_le and h^{7+16j} ≤ h⁷. Lean 4 core only, no axioms.
-/
import ym.GapBothJ
import ym.CauchyBoxJ
import ym.R7

set_option linter.unusedVariables false

namespace GapBothBoxJ

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Z⁴, after j Migdal steps from Cone(2⁻⁸)**: box-order Cauchy estimate and clustering with decay 2^{-(7+16j)}. -/
theorem both_box_flow_d4_j (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a0 : List R) (ha0 : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: a0)) (Lm j : Nat) :
    (∀ (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid 4 p) (p0 : Pq)
    (tr : Nat → List G → R) (Ob : List G → R) (K1 : R)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Ob)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Ob)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.one K1) (hUpb : ∀ x, O.le (K.neg K1) (Ob x) ∧ O.le (Ob x) K1)
    (hp0 : p0.1.length = 4)
    (n : Nat) (y : Nat → Nat) (M0 : List Bool) (hM0 : M0.length = Pn.length)
    (hyl : ∀ j, y j < Pn.length) (hoff : ∀ i, i < n → nthB M0 (y i) = false)
    (hyinj : ∀ i j, i < n → j < n → y i = y j → i = j)
    (Kk N : Nat) (hfar : ∀ i, i < n → Kk + 2 ≤ LinfDist.dist p0.1 (VolOrder.nthP Pn (y i)).1 ∧
      LinfDist.dist p0.1 (VolOrder.nthP Pn (y i)).1 < N + 2),
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (MigdalCone.mkIt K O F Lm a0 j) (ChiBound.c K (tr i x))
    let sw := F.inv (K.add K.one (pwR K h (5 + (6 + 16 * j) + 7)))
    let κ := K.add K.one (pwR K h (5 + (6 + 16 * j) + 4))
    let w : Nat → List G → R := fun i x => K.add sw (K.mul sw (f0 i x))
    let a : Nat → R := fun i => E K O F (ZxH K O H w (VolOrder.Ms M0 y i) Ob) (ZxH K O H w (VolOrder.Ms M0 y i) (fun _ => K.one))
    let C := K.mul h (K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) (4 * (2 * 4) + 4 * (2 * 4))))
      (pwR K (K.add K.one (pwR K h (5 + 1))) (4 * (2 * 4) + 4 * (2 * 4))))
    let s := 4 * 4 * 5 ^ p0.1.length
    let r := K.mul (pwR K h (6 + 16 * j + 1)) (natR K (3 ^ p0.1.length))
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (Geom.tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)))
    ∧ (∀ (LL : List Lk) (hLL : nodupL LL) (hL : LL.length = L) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid 4 p) (p0 q0 : Pq)
    (hpq : disjN (vec LL p0) (vec LL q0))
    (tr : Nat → List G → R) (Up Uq : List G → R) (K1 : R) (Rr : Nat)
    (htd : ∀ i, depOn (spP L (Pn.map (vec LL)) i) (tr i)) (hUp : depOn ((vec LL p0).map nzb) Up)
    (hUq : depOn ((vec LL q0).map nzb) Uq)
    (hta : ∀ i, H.adm (tr i)) (hUpa : H.adm Up) (hUqa : H.adm Uq)
    (htr : ∀ i x, O.le (K.neg (K.add K.one K.one)) (tr i x) ∧ O.le (tr i x) (K.add K.one K.one))
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hdist : ¬ dcl (Rr + 1) p0.1 q0.1)
    (M : List Bool) (hM : M.length = Pn.length),
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 (MigdalCone.mkIt K O F Lm a0 j) (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (5 + (6 + 16 * j) + 7)))
    let κ := K.add K.one (pwR K h (5 + (6 + 16 * j) + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (5 + (6 + 16 * j) + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) := by
  have hka : 5 + (6 + 16 * j) + 7 ≤ 16 * j + 29 := by lib_nat_le
  have hd8' : 4 * (2 * 4) ≤ 2 ^ (5 + (6 + 16 * j)) :=
    Nat.le_trans (by decide) (GapBothJ.pow2_le_add 5 (6 + 16 * j))
  have e : 5 + (6 + 16 * j) + 2 = 7 + (6 + 16 * j) := by lib_nat
  have hd16 : 2 * (4 * (2 * 4) + 1) ≤ 2 ^ (5 + (6 + 16 * j) + 2) := by
    rw [e]; exact Nat.le_trans (by decide) (GapBothJ.pow2_le_add 7 (6 + 16 * j))
  have hcf := MigdalDecay.mk_decay K O F h1 h10 h hh h0 a0 ha0 Lm j
  refine ⟨fun LL hLL hL Pn hnd hv p0 tr Ob K1 htd hUp hta hUpa htr hK1 hUpb hp0 n y M0 hM0 hyl hoff hyinj Kk N hfar => ?_,
    (GapBothJ.both_of_coneJ K O F H 4 5 (6 + 16 * j) j hka (by decide) hd8' hd16 DH h1 h10 h hh h0 _ hcf).2⟩
  have hl := GapInputs.hle_one K O h1 h hh h0
  have hr1 : O.le (K.mul (pwR K h (6 + 16 * j + 1)) (natR K (3 ^ p0.1.length))) K.one := by
    rw [hp0]
    have m := ConeBound.pw_anti K O h1 h h0 hl (6 + 16 * j + 1) 7 (by lib_nat_le)
    have n0 : O.le K.zero (natR K (3 ^ 4)) := Geom.natR_nn K O h1 _
    exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ m n0) (R7.r7_le K O h1 h hh h0)
  exact CauchyBoxJ.cauchy_boxJ K O F H 4 5 (6 + 16 * j) j hka (by decide) hd16 DH h1 h10 h hh h0 LL hLL hL Pn hnd hv p0 _ hcf
    tr Ob K1 htd hUp hta hUpa htr hK1 hUpb hp0 n y M0 hM0 hyl hoff hyinj Kk N hfar hr1

end GapBothBoxJ

#print axioms GapBothBoxJ.both_box_flow_d4_j
