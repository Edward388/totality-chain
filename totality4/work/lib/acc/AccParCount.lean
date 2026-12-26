/-
  lib/acc/AccParCount.lean — T46 shared library, P vs NP cell 5' (round 1323, counting parity-tracking units).
  unit_countD: AccUnitDeg.unit_count for parity-tracking units (AccParCirc.NeutD on large gates with tracking bits):
  m candidate units, pairwise disjoint, every small gate reading positions of at most D units, give
  m (t + 1) <= sumDegU + 11 (t D + 2)(t + 1) for every t. par_circ_any: AccParCirc.par_circ from any input of
  length n (base input by AccUnitAll.apAll). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitDeg
import lib.acc.AccParCirc
namespace LibAccParCount
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccPatch (ap)
open LibAccUnitW (mk csum Nodup LtL len_ap)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitCirc (A DL Hd Zs)
open LibAccUnitAll (apAll dall_of apAll_comm len_apAll ap_idem)
open LibAccParCirc (GD prj NeutD PWD par_circ)
open LibAccIndepGreedy (cnt filt AllP allP_mono allP_filt allP_filt_f allP_and cnt_filt_le len_filt)
open LibAccConfDeg (cnt_or cnt_and)
open LibAccGreedyR (greedyR PWR pw_greedyR len_greedyR allP_greedyR)
open LibAccUnitPick (zlB shareU cfU cfU_refl ups len_ups lt_ups mapU tk len_tk allP_tk pwr_tk len_mapU hd_of)
open LibAccUnitDeg (degU FanU sumDegU cnt_shareU hiU markovU cnt_beq_le fanU_filt)

theorem zs_apAllD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) : ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool),
    PWD n L G us → Zs (apAll y us) us
  | [], _, _ => trivial
  | u :: us, y, hp => by
    refine ⟨?_, zs_apAllD n L G us (ap y (A u)) hp.2.2⟩
    show ap (apAll (ap y (A u)) us) (A u) = apAll (ap y (A u)) us
    rw [apAll_comm u us _ (dall_of G u us hp.2.1)]
    show apAll (ap (ap y (mk u.1 u.2.1)) (mk u.1 u.2.1)) us = apAll (ap y (mk u.1 u.2.1)) us
    rw [ap_idem u.2.1 u.1 y hp.1.1]

/-- **par_circ_any.** -/
theorem par_circ_any (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (us : List LibAccUnitCirc.Unit) (hl : us.length = 11) (hp : PWD n L G us) : False :=
  par_circ n L G psi hc (apAll x us) (by rw [len_apAll]; exact hx) us hl hp (zs_apAllD n L G us x hp)

theorem pw_ofD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (m : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ NeutD (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
    (hdis : ∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1) :
    ∀ l : List Nat, AllP (fun j => j < m) l → PWR (cfU G U) l → PWD n L G (mapU U l)
  | [], _, _ => trivial
  | p :: l, hl, h => ⟨hu p hl.1, hd_of n G U m hdis p hl.1 l hl.2 h.1, pw_ofD n L G U m hu hdis l hl.2 h.2⟩


/-- **unit_pick_lD.** -/
theorem unit_pick_lD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (U : Nat → LibAccUnitCirc.Unit) (m K : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ NeutD (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
    (hdis : ∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1)
    (l : List Nat) (hl : AllP (fun j => j < m) l)
    (hK : AllP (fun p => cnt (cfU G U p) l ≤ K) l) : l.length < 11 * (K + 1) := by
  cases Nat.lt_or_ge l.length (11 * (K + 1)) with
  | inl h => exact h
  | inr h =>
    have hg := len_greedyR (cfU G U) (cfU_refl G U) K l.length l (Nat.le_refl _) hK
    generalize hgd : greedyR (cfU G U) l.length l = g at hg
    have h11 : 11 ≤ g.length := by
      cases Nat.lt_or_ge g.length 11 with
      | inr q => exact q
      | inl q =>
        have : (K + 1) * g.length < (K + 1) * 11 := Nat.mul_lt_mul_of_pos_left q (Nat.succ_pos K)
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h hg) (Nat.lt_of_lt_of_le this (Nat.le_of_eq (Nat.mul_comm (K + 1) 11))))
          (Nat.lt_irrefl _)
    have hlt : AllP (fun j => j < m) g := hgd ▸ allP_greedyR (cfU G U) l.length l hl
    have hpw : PWR (cfU G U) g := hgd ▸ pw_greedyR (cfU G U) l.length l
    exact (par_circ_any n L G psi hc x hx (mapU U (tk 11 g))
      (by rw [len_mapU, len_tk 11 g h11])
      (pw_ofD n L G U m hu hdis (tk 11 g) (allP_tk 11 g hlt) (pwr_tk _ 11 g hpw))).elim


/-- **unit_countD.** -/
theorem unit_countD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (U : Nat → LibAccUnitCirc.Unit) (m D t : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ NeutD (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
    (hdis : ∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1)
    (hF : FanU D U (ups m) G) :
    m * (t + 1) ≤ sumDegU G U (ups m) + 11 * (t * D + 2) * (t + 1) := by
  generalize hlo : filt (fun p => !hiU G U t p) (ups m) = lo
  have hlen : lo.length + cnt (hiU G U t) (ups m) = m := by rw [← hlo, len_filt, len_ups]
  have hlt : AllP (fun j => j < m) lo := hlo ▸ allP_filt _ _ (lt_ups m)
  have hdeg : AllP (fun p => degU G (U p).1 ≤ t) lo := hlo ▸ allP_mono (fun p (h : (!hiU G U t p) = true) => by
    unfold hiU at h
    cases hc : Nat.ble (degU G (U p).1) t
    · rw [hc] at h; exact Bool.noConfusion h
    · exact Nat.le_of_ble_eq_true hc) _ (allP_filt_f _ (ups m))
  have hFl : FanU D U lo G := hlo ▸ fanU_filt D U _ (ups m) G hF
  have hK : AllP (fun p => cnt (cfU G U p) lo ≤ t * D + 1) lo := by
    refine allP_mono (fun p hp => ?_) _ hdeg
    refine Nat.le_trans (cnt_or (fun q => Nat.beq q p) (fun q => shareU G (U p).1 (U q).1) lo) ?_
    have h1 : cnt (fun q => Nat.beq q p) lo ≤ 1 :=
      Nat.le_trans (hlo ▸ cnt_filt_le (fun q => Nat.beq q p) _ (ups m)) (cnt_beq_le p m)
    have h2 := Nat.le_trans (cnt_shareU D U lo (U p).1 G hFl) (Nat.mul_le_mul_right D hp)
    exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq (Nat.add_comm 1 (t * D)))
  have hp := unit_pick_lD n L G psi hc x hx U m (t * D + 1) hu hdis lo hlt hK
  have hm := markovU G U t (ups m)
  generalize sumDegU G U (ups m) = S at hm ⊢
  rw [← hlen]
  generalize lo.length = a at hp
  generalize cnt (hiU G U t) (ups m) = b at hm
  have ha : a * (t + 1) ≤ 11 * (t * D + 2) * (t + 1) := Nat.mul_le_mul_right (t + 1) (Nat.le_of_lt hp)
  have e : (a + b) * (t + 1) = b * (t + 1) + a * (t + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add hm ha

end LibAccParCount

#print axioms LibAccParCount.zs_apAllD
#print axioms LibAccParCount.par_circ_any
#print axioms LibAccParCount.pw_ofD
#print axioms LibAccParCount.unit_pick_lD
#print axioms LibAccParCount.unit_countD
