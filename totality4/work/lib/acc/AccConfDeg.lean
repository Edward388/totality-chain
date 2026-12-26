/-
  lib/acc/AccConfDeg.lean — T46 shared library, P vs NP cell 5' (round 1254, conflicts versus degree).
  cnt_share: if every gate of G reads at most D positions of l, a position p shares a gate with at most
  deg G p * D positions of l. markov: (number of positions of degree > t) * (t + 1) <= wires of G into l.
  lo_conf: among positions of degree <= t, each conflicts with at most 1 + t D of them (positions occur once).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIndepGreedy
namespace LibAccConfDeg
open LibAccIndepGreedy (rd shareB cf cnt filt AllP deg sumDeg FanL allP_filt allP_filt_f allP_and allP_mono
  cnt_filt_le len_filt)

theorem cnt_or (f g : Nat → Bool) : ∀ l : List Nat, cnt (fun q => f q || g q) l ≤ cnt f l + cnt g l
  | [] => Nat.le_refl 0
  | q :: l => by
    have ih := cnt_or f g l
    show cond (f q || g q) _ _ ≤ cond (f q) (cnt f l + 1) (cnt f l) + cond (g q) (cnt g l + 1) (cnt g l)
    cases f q <;> cases g q
    · exact ih
    · exact Nat.succ_le_succ ih
    · exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq (Nat.succ_add _ _).symm)
    · exact Nat.le_trans (Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq (Nat.succ_add _ _).symm)) (Nat.le_succ _)

theorem cnt_and (b : Bool) (f : Nat → Bool) : ∀ l : List Nat, cnt (fun q => b && f q) l = cond b (cnt f l) 0
  | [] => by cases b <;> rfl
  | q :: l => by
    have ih := cnt_and b f l
    cases b
    · show cnt (fun q => false && f q) l = 0; rw [ih]; rfl
    · show cond (f q) (cnt (fun q => true && f q) l + 1) (cnt (fun q => true && f q) l) = cnt f (q :: l)
      rw [ih]; rfl

theorem cnt_share (D : Nat) (l : List Nat) (p : Nat) : ∀ G : List (List Nat × Nat), FanL D l G →
    cnt (shareB G p) l ≤ deg G p * D
  | [], _ => Nat.le_of_eq ((cnt_false l).trans (Nat.zero_mul D).symm)
  | (ws, c) :: G, h => by
    have ih := cnt_share D l p G h.2
    have s := cnt_or (fun q => rd ws p && rd ws q) (shareB G p) l
    rw [cnt_and] at s
    show cnt (fun q => (rd ws p && rd ws q) || shareB G p q) l ≤ cond (rd ws p) (deg G p + 1) (deg G p) * D
    refine Nat.le_trans s ?_
    cases rd ws p
    · show 0 + cnt (shareB G p) l ≤ deg G p * D; rw [Nat.zero_add]; exact ih
    · show cnt (rd ws) l + cnt (shareB G p) l ≤ (deg G p + 1) * D
      rw [Nat.succ_mul, Nat.add_comm (deg G p * D) D]
      exact Nat.add_le_add h.1 ih
where
  cnt_false : ∀ l : List Nat, cnt (shareB [] p) l = 0
    | [] => rfl
    | _ :: l => cnt_false l

/-- Positions of degree more than t. -/
def hiF (G : List (List Nat × Nat)) (t : Nat) (p : Nat) : Bool := !Nat.ble (deg G p) t

/-- Positions of degree at most t. -/
def lo (G : List (List Nat × Nat)) (t : Nat) (l : List Nat) : List Nat := filt (fun p => !hiF G t p) l

theorem markov (G : List (List Nat × Nat)) (t : Nat) : ∀ l : List Nat, cnt (hiF G t) l * (t + 1) ≤ sumDeg G l
  | [] => by show 0 * (t + 1) ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | p :: l => by
    have ih := markov G t l
    show cond (hiF G t p) (cnt (hiF G t) l + 1) (cnt (hiF G t) l) * (t + 1) ≤ deg G p + sumDeg G l
    cases hb : hiF G t p
    · exact Nat.le_trans ih (Nat.le_add_left _ _)
    · show (cnt (hiF G t) l + 1) * (t + 1) ≤ deg G p + sumDeg G l
      have hd : t + 1 ≤ deg G p := by
        unfold hiF at hb
        cases hc : Nat.ble (deg G p) t
        · exact Nat.gt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hc; exact Bool.noConfusion hc)
        · rw [hc] at hb; exact Bool.noConfusion hb
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hd ih

theorem len_lo (G : List (List Nat × Nat)) (t : Nat) (l : List Nat) :
    (lo G t l).length + cnt (hiF G t) l = l.length := len_filt (hiF G t) l

theorem deg_lo (G : List (List Nat × Nat)) (t : Nat) (l : List Nat) : AllP (fun p => deg G p ≤ t) (lo G t l) :=
  allP_mono (fun p (h : (!hiF G t p) = true) => by
    unfold hiF at h
    cases hc : Nat.ble (deg G p) t
    · rw [hc] at h; exact Bool.noConfusion h
    · exact Nat.le_of_ble_eq_true hc) _ (allP_filt_f _ l)

/-- **lo_conf.** In the positions of degree at most t, each position conflicts with at most 1 + t D of them,
    if every gate of G reads at most D positions of l and each position occurs at most once in l. -/
theorem lo_conf (G : List (List Nat × Nat)) (D t : Nat) (l : List Nat) (hF : FanL D l G)
    (hu : AllP (fun p => cnt (fun q => Nat.beq q p) l ≤ 1) l) :
    AllP (fun p => cnt (cf G p) (lo G t l) ≤ 1 + t * D) (lo G t l) := by
  refine allP_mono (fun p hp => ?_) _ (allP_and _ (allP_filt _ l hu) (deg_lo G t l))
  refine Nat.le_trans (cnt_filt_le _ _ l) ?_
  refine Nat.le_trans (cnt_or (fun q => Nat.beq q p) (shareB G p) l) ?_
  exact Nat.add_le_add hp.1 (Nat.le_trans (cnt_share D l p G hF) (Nat.mul_le_mul_right D hp.2))

end LibAccConfDeg

#print axioms LibAccConfDeg.cnt_or
#print axioms LibAccConfDeg.cnt_and
#print axioms LibAccConfDeg.cnt_share
#print axioms LibAccConfDeg.markov
#print axioms LibAccConfDeg.len_lo
#print axioms LibAccConfDeg.deg_lo
#print axioms LibAccConfDeg.lo_conf
