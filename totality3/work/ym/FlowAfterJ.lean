/-
  ym/FlowAfterJ — T45, G34: the j-step results restarted at any step k where the flow enters Cone(2⁻⁸): mkIt_add
  (mkIt (k + j) = mkIt^j ∘ mkIt^k) and after_k — if 1 :: mkIt^k a ∈ Cone(2⁻⁸) then for every j the weight after k + j steps
  has the Z⁴ box-order Cauchy estimate and clustering with decay 2^{-(7+16j)} (BoxBoth j). Lean 4 core only, no axioms.
-/
import ym.GapBothBoxJ

set_option linter.unusedVariables false

namespace FlowAfterJ

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

theorem mkIt_add (Lm : Nat) (a : List R) (k : Nat) : ∀ j,
    MigdalCone.mkIt K O F Lm a (k + j) = MigdalCone.mkIt K O F Lm (MigdalCone.mkIt K O F Lm a k) j
  | 0 => rfl
  | j + 1 => by
    show (MigdalCone.mk K O F Lm (MigdalCone.mkIt K O F Lm a (k + j))).tail
      = (MigdalCone.mk K O F Lm (MigdalCone.mkIt K O F Lm (MigdalCone.mkIt K O F Lm a k) j)).tail
    rw [mkIt_add Lm a k j]

/-- Z⁴ box-order Cauchy estimate and clustering with exponent ad = 6 + 16j for the weight built from cf. -/
@[reducible] def BoxBoth (h : R) (j : Nat) (cf : List R) : Prop :=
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
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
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
    let f0 : Nat → List G → R := fun i x => SU2Char.dot K 1 cf (ChiBound.c K (tr i x))
    let s := F.inv (K.add K.one (pwR K h (5 + (6 + 16 * j) + 7)))
    let κ := K.add K.one (pwR K h (5 + (6 + 16 * j) + 4))
    let w : Nat → List G → R := fun i x => K.add s (K.mul s (f0 i x))
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    let sc := cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p0) (vec LL q0))))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) sc))
      (K.mul (pwR K (K.add K.one (pwR K h (5 + (6 + 16 * j) + 1))) sc) (pwR K h Rr))
    O.le (K.neg (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)))))

/-- **Restart at the entrance step k:** Cone(2⁻⁸) at step k ⇒ BoxBoth j at step k + j, for every j. -/
theorem after_k (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (Lm : Nat) (a : List R) (k : Nat)
    (hk : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: MigdalCone.mkIt K O F Lm a k)) (j : Nat) :
    BoxBoth K O F H h j (MigdalCone.mkIt K O F Lm a (k + j)) := by
  rw [mkIt_add K O F Lm a k j]
  exact GapBothBoxJ.both_box_flow_d4_j K O F H DH h1 h10 h hh h0 _ hk Lm j

end FlowAfterJ

#print axioms FlowAfterJ.mkIt_add
#print axioms FlowAfterJ.after_k
