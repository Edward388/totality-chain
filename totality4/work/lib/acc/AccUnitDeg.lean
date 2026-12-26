/-
  lib/acc/AccUnitDeg.lean — T46 shared library, P vs NP cell 5' (round 1299, unit route for W66, counting units).
  unit_count: m candidate units of a depth-2 MOD_6 circuit computing the second count bit (per-unit conditions,
  pairwise disjoint), every small gate reading positions of at most D units (FanU). Then for every threshold t,
  m * (t + 1) <= sumDegU + 11 * (t * D + 2) * (t + 1), where sumDegU is the number of (small gate, unit) incidences.
  Proof: units of small-gate degree > t are at most sumDegU / (t + 1) (markovU); among the others every unit
  conflicts with at most 1 + t D (cnt_shareU), so unit_pick_l bounds their number by 11 (t D + 2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitPick
import lib.acc.AccConfDeg
namespace LibAccUnitDeg
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccUnitW (csum Nodup LtL)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitCirc (Neut DL)
open LibAccIndepGreedy (cnt filt AllP allP_mono allP_filt allP_filt_f allP_and cnt_filt_le len_filt)
open LibAccConfDeg (cnt_or cnt_and)
open LibAccGreedyR (greedyR PWR pw_greedyR len_greedyR allP_greedyR)
open LibAccUnitPick (zlB shareU cfU cfU_refl ups len_ups lt_ups mapU tk len_tk allP_tk pwr_tk len_mapU pw_of)

/-- **unit_pick_l.** The list form of AccUnitPick.unit_pick. -/
theorem unit_pick_l (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (U : Nat → LibAccUnitCirc.Unit) (m K : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ Neut (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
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
    exact (LibAccUnitAll.unit_circ_any n L G psi hc x hx (mapU U (tk 11 g))
      (by rw [len_mapU, len_tk 11 g h11])
      (pw_of n L G U m hu hdis (tk 11 g) (allP_tk 11 g hlt) (pwr_tk _ 11 g hpw))).elim

/-- Number of small gates reading some position of ps. -/
def degU : List (List Nat × Nat) → List Nat → Nat
  | [], _ => 0
  | (ws, _) :: G, ps => cond (!zlB ws ps) (degU G ps + 1) (degU G ps)

/-- Every gate of G reads positions of at most D units of l. -/
def FanU (D : Nat) (U : Nat → LibAccUnitCirc.Unit) (l : List Nat) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => cnt (fun q => !zlB ws (U q).1) l ≤ D ∧ FanU D U l G

def sumDegU (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) : List Nat → Nat
  | [] => 0
  | q :: l => degU G (U q).1 + sumDegU G U l

theorem cnt_false0 (U : Nat → LibAccUnitCirc.Unit) (ps : List Nat) : ∀ l : List Nat, cnt (fun q => shareU [] ps (U q).1) l = 0
  | [] => rfl
  | _ :: l => cnt_false0 U ps l

theorem cnt_shareU (D : Nat) (U : Nat → LibAccUnitCirc.Unit) (l : List Nat) (ps : List Nat) :
    ∀ G : List (List Nat × Nat), FanU D U l G → cnt (fun q => shareU G ps (U q).1) l ≤ degU G ps * D
  | [], _ => Nat.le_of_eq ((cnt_false0 U ps l).trans (Nat.zero_mul D).symm)
  | (ws, c) :: G, h => by
    have ih := cnt_shareU D U l ps G h.2
    have s := cnt_or (fun q => !zlB ws ps && !zlB ws (U q).1) (fun q => shareU G ps (U q).1) l
    rw [cnt_and] at s
    show cnt (fun q => (!zlB ws ps && !zlB ws (U q).1) || shareU G ps (U q).1) l ≤ cond (!zlB ws ps) (degU G ps + 1) (degU G ps) * D
    refine Nat.le_trans s ?_
    cases (!zlB ws ps)
    · show 0 + cnt (fun q => shareU G ps (U q).1) l ≤ degU G ps * D; rw [Nat.zero_add]; exact ih
    · show cnt (fun q => !zlB ws (U q).1) l + cnt (fun q => shareU G ps (U q).1) l ≤ (degU G ps + 1) * D
      rw [Nat.succ_mul, Nat.add_comm (degU G ps * D) D]
      exact Nat.add_le_add h.1 ih

def hiU (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (t : Nat) (p : Nat) : Bool := !Nat.ble (degU G (U p).1) t

theorem markovU (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (t : Nat) :
    ∀ l : List Nat, cnt (hiU G U t) l * (t + 1) ≤ sumDegU G U l
  | [] => by show 0 * (t + 1) ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | p :: l => by
    have ih := markovU G U t l
    show cond (hiU G U t p) (cnt (hiU G U t) l + 1) (cnt (hiU G U t) l) * (t + 1) ≤ degU G (U p).1 + sumDegU G U l
    cases hb : hiU G U t p
    · exact Nat.le_trans ih (Nat.le_add_left _ _)
    · show (cnt (hiU G U t) l + 1) * (t + 1) ≤ degU G (U p).1 + sumDegU G U l
      have hd : t + 1 ≤ degU G (U p).1 := by
        unfold hiU at hb
        cases hc : Nat.ble (degU G (U p).1) t
        · exact Nat.gt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hc; exact Bool.noConfusion hc)
        · rw [hc] at hb; exact Bool.noConfusion hb
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hd ih

theorem cnt_beq_ge (p : Nat) : ∀ m : Nat, m ≤ p → cnt (fun q => Nat.beq q p) (ups m) = 0
  | 0, _ => rfl
  | m + 1, h => by
    show cond (Nat.beq m p) (cnt (fun q => Nat.beq q p) (ups m) + 1) (cnt (fun q => Nat.beq q p) (ups m)) = 0
    have hne : Nat.beq m p = false := by
      cases e : Nat.beq m p
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e ▸ h) (Nat.not_succ_le_self m)
    rw [hne]; exact cnt_beq_ge p m (Nat.le_of_succ_le h)

theorem cnt_beq_le (p : Nat) : ∀ m : Nat, cnt (fun q => Nat.beq q p) (ups m) ≤ 1
  | 0 => Nat.zero_le 1
  | m + 1 => by
    show cond (Nat.beq m p) (cnt (fun q => Nat.beq q p) (ups m) + 1) (cnt (fun q => Nat.beq q p) (ups m)) ≤ 1
    cases e : Nat.beq m p
    · exact cnt_beq_le p m
    · show cnt (fun q => Nat.beq q p) (ups m) + 1 ≤ 1
      rw [cnt_beq_ge p m (Nat.le_of_eq (Nat.eq_of_beq_eq_true e))]; exact Nat.le_refl 1

theorem fanU_filt (D : Nat) (U : Nat → LibAccUnitCirc.Unit) (f : Nat → Bool) (l : List Nat) :
    ∀ G : List (List Nat × Nat), FanU D U l G → FanU D U (filt f l) G
  | [], _ => trivial
  | (_, _) :: G, h => ⟨Nat.le_trans (cnt_filt_le _ _ l) h.1, fanU_filt D U f l G h.2⟩

/-- **unit_count.** -/
theorem unit_count (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (U : Nat → LibAccUnitCirc.Unit) (m D t : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ Neut (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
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
  have hp := unit_pick_l n L G psi hc x hx U m (t * D + 1) hu hdis lo hlt hK
  have hm := markovU G U t (ups m)
  generalize sumDegU G U (ups m) = S at hm ⊢
  rw [← hlen]
  generalize lo.length = a at hp
  generalize cnt (hiU G U t) (ups m) = b at hm
  have ha : a * (t + 1) ≤ 11 * (t * D + 2) * (t + 1) := Nat.mul_le_mul_right (t + 1) (Nat.le_of_lt hp)
  have e : (a + b) * (t + 1) = b * (t + 1) + a * (t + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add hm ha

end LibAccUnitDeg

#print axioms LibAccUnitDeg.unit_pick_l
#print axioms LibAccUnitDeg.cnt_false0
#print axioms LibAccUnitDeg.cnt_shareU
#print axioms LibAccUnitDeg.markovU
#print axioms LibAccUnitDeg.cnt_beq_ge
#print axioms LibAccUnitDeg.cnt_beq_le
#print axioms LibAccUnitDeg.fanU_filt
#print axioms LibAccUnitDeg.unit_count
