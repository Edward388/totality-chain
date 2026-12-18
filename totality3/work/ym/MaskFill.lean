/-
  ym/MaskFill — T45C-g5 step g5-9c (iii): two masks M ≤ M' of plaquettes are joined by switching on the missing
  plaquettes one at a time; hence the Cauchy estimate of ym/CauchyTorus for any two masks of one periodic box that
  both contain the touch ball of radius Kk + 1 around the observable.
    Ms_congr     the volumes depend only on the order up to the given step
    fill         **an order of the missing positions**
    cauchy_M     **|⟨Up⟩_M' − ⟨Up⟩_M| ≤ T, (1 − r) T ≤ κ C s r^Kk**, for all masks ball(Kk + 1) ⊆ M ⊆ M'
  Lean 4 core only, no axioms.
-/
import ym.WSplit
import ym.CauchyTorus
import ym.VolOrder

namespace MaskFill

open YMChain hiding Site sites up planes tsh
open LinkIntegral Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat VolOrder
  Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing TorusIdx TorusSh TorusSites TorusDeg TorusFar WilsonMatch
  GapWilson CauchyTorus

theorem Ms_congr (M : List Bool) (y y' : Nat → Nat) : ∀ n, (∀ i, i < n → y i = y' i) → Ms M y n = Ms M y' n
  | 0, _ => rfl
  | n + 1, h => by
    show upd (Ms M y n) (y n) true = upd (Ms M y' n) (y' n) true
    rw [h n (Nat.lt_succ_self n), Ms_congr M y y' n (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- the order, position by position -/
theorem fill_aux (M M' : List Bool) (hle : leB M M') (hpos : 0 < M.length) : ∀ k, k ≤ M.length →
    ∃ (n : Nat) (y : Nat → Nat), (∀ j, y j < M.length) ∧ (∀ i, i < n → y i < k) ∧
      (∀ i j, i < n → j < n → y i = y j → i = j) ∧ (∀ i, i < n → nthB M (y i) = false) ∧
      (∀ z, z < k → nthB (Ms M y n) z = nthB M' z)
  | 0, _ => ⟨0, fun _ => 0, fun _ => hpos, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨n, y, hy, hlt, hinj, hoff, hz⟩ := fill_aux M M' hle hpos k (Nat.le_of_succ_le hk)
    have keepk : nthB (Ms M y n) k = nthB M k := Ms_keep M y hy k n (fun j hj => Nat.ne_of_lt (hlt j hj))
    cases eM : nthB M k with
    | true =>
      refine ⟨n, y, hy, fun i hi => Nat.lt_succ_of_lt (hlt i hi), hinj, hoff, fun z hzk => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzk) with
      | inl g => exact hz z g
      | inr g => rw [g, keepk, eM]; exact (of_leB M M' hle k eM).symm
    | false =>
      cases eM' : nthB M' k with
      | false =>
        refine ⟨n, y, hy, fun i hi => Nat.lt_succ_of_lt (hlt i hi), hinj, hoff, fun z hzk => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzk) with
        | inl g => exact hz z g
        | inr g => rw [g, keepk, eM, eM']
      | true =>
        let y' : Nat → Nat := fun i => if i = n then k else y i
        have yn : y' n = k := if_pos rfl
        have yl : ∀ i, i < n → y' i = y i := fun i hi => if_neg (Nat.ne_of_lt hi)
        have split : ∀ i, i < n + 1 → i < n ∨ i = n := fun i hi => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
        have hy' : ∀ j, y' j < M.length := fun j => by
          cases Nat.decEq j n with
          | isTrue e => rw [e, yn]; exact hk
          | isFalse ne => rw [show y' j = y j from if_neg ne]; exact hy j
        refine ⟨n + 1, y', hy', fun i hi => ?_, fun i j hi hj e => ?_, fun i hi => ?_, fun z hzk => ?_⟩
        · cases split i hi with
          | inl g => rw [yl i g]; exact Nat.lt_succ_of_lt (hlt i g)
          | inr g => rw [g, yn]; exact Nat.lt_succ_self k
        · cases split i hi with
          | inl g =>
            cases split j hj with
            | inl g' => rw [yl i g, yl j g'] at e; exact hinj i j g g' e
            | inr g' => rw [yl i g, g', yn] at e; exact absurd e (Nat.ne_of_lt (hlt i g))
          | inr g =>
            cases split j hj with
            | inl g' => rw [g, yn, yl j g'] at e; exact absurd e.symm (Nat.ne_of_lt (hlt j g'))
            | inr g' => rw [g, g']
        · cases split i hi with
          | inl g => rw [yl i g]; exact hoff i g
          | inr g => rw [g, yn]; exact eM
        · show nthB (upd (Ms M y' n) (y' n) true) z = _
          rw [yn, Ms_congr M y' y n yl, nth_upd _ _ _ _ (by rw [Ms_len]; exact hk)]
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzk) with
          | inl g => rw [if_neg (Nat.ne_of_lt g)]; exact hz z g
          | inr g => rw [if_pos g, g, eM']

/-- **an order of the positions missing from M** -/
theorem fill (M M' : List Bool) (hle : leB M M') (hpos : 0 < M.length) :
    ∃ (n : Nat) (y : Nat → Nat), (∀ j, y j < M.length) ∧ (∀ i j, i < n → j < n → y i = y j → i = j) ∧
      (∀ i, i < n → nthB M (y i) = false) ∧ Ms M y n = M' := by
  obtain ⟨n, y, hy, _, hinj, hoff, hz⟩ := fill_aux M M' hle hpos M.length (Nat.le_refl _)
  have hl : (Ms M y n).length = M'.length := (Ms_len M y n).trans (leB_len _ _ hle)
  have pt : ∀ z, nthB (Ms M y n) z = nthB M' z := fun z => by
    cases Nat.lt_or_ge z M.length with
    | inl g => exact hz z g
    | inr g => rw [nthB_ge _ z (by rw [Ms_len]; exact g), nthB_ge _ z (by rw [← leB_len _ _ hle]; exact g)]
  exact ⟨n, y, hy, hinj, hoff, leB_antisymm _ _ (leB_of _ _ hl (fun i h => (pt i).symm.trans h))
    (leB_of _ _ hl.symm (fun i h => (pt i).trans h))⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
set_option maxHeartbeats 2000000 in
/-- **the Cauchy estimate for two masks of one periodic box** -/
theorem cauchy_M (hN : 0 < G.N) (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (Ds : Nat) (p : List Nat) (hp : cnt ((PV H0).map (fun r => touch r p)) ≤ Ds) (hpL : p.length = nLinks H0)
    (Up : MP) (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Up)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (m κ u x y : Q)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hmne : m ≠ ratR.zero) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hP0 : 0 < (PV H0).length) (Kk : Nat) (M M' : List Bool) (hM : M.length = (PV H0).length) (hle : leB M M')
    (hball : ∀ i, nthB (ball (fun r => touch r p) (PV H0) (Kk + 1)) i = true → nthB M i = true)
    (b s : Nat) (hb : b = 4 * 24 + 2) (hs : s = Ds * (b * b) + 1)
    (hr1 : ratO.le (ratR.mul u (natR ratR b)) ratR.one) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let a : List Bool → Q := fun M => OField.E ratR ratO WilsonZdE.ratF (ZxE ratR ratO HW w M Up)
      (ZxE ratR ratO HW w M (HW.const ratR.one))
    let K1 := ratR.add ratR.one (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
    let C := Cst ratR WSplit.hq K1 κ y (Ds + 4 * 24)
    let r := ratR.mul u (natR ratR b)
    let T := ratR.mul (ratR.mul (ratR.mul κ C) (natR ratR s)) (Geom.tail ratR r Kk ((PV H0).length + Kk + 1))
    ratO.le (ratR.neg T) (ratR.add (a M') (ratR.neg (a M))) ∧ ratO.le (ratR.add (a M') (ratR.neg (a M))) T ∧
      ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg r)) T)
        (ratR.mul (ratR.mul (ratR.mul κ C) (natR ratR s)) (pwR ratR r Kk)) := by
  have hpos : 0 < M.length := by
    rw [hM]
    exact hP0
  obtain ⟨n, yv, hyl, hinj, hoff, eM⟩ := fill M M' hle hpos
  have c := cauchy_T G h hh hN H0 β hβ N Ds p hp hpL Up bp hUp m κ u x y hmε hm hmne hm1 hκ1 hκm hu0 hu1 hx hy hsmall hxy
    n yv (Ms M yv) hM (fun _ => rfl) (Ms_off M yv hyl n hoff hinj) (fun i _ => by rw [← hM]; exact hyl i)
    (nodup_map_rng yv n hinj) Kk (fun i hi => by
      cases e : nthB (ball (fun r => touch r p) (PV H0) (Kk + 1)) (yv i) with
      | false => rfl
      | true => have t := hball _ e; rw [hoff i hi] at t; exact absurd t Bool.noConfusion)
    b s hb hs hr1
  rw [← eM]
  exact c

end

end MaskFill

#print axioms MaskFill.fill
#print axioms MaskFill.cauchy_M
