/-
  lib/acc/AccLowDegLarge.lean — T46 shared library, P vs NP cell 5' (round 1141). In an XOR of 0/1-weight MOD_3 gates
  computing the second count bit, if every gate outside q has support size at most U (U >= 2), the gates in q alone
  (others given the zero table) have degree below U + 1 (low_deg_large): every subset XOR over at least U + 1
  positions vanishes, since the second count bit's does (sub_b2) and each small gate misses a position of the list
  (len_le_cnt: a duplicate-free list inside a support is no longer than the support).
    len_le_cnt, low_deg_large
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCoverB
namespace LibAccLowDegLarge
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f sub_b2)
open LibAccFacetCount (cntS cntS_all xsF_congr)
open LibAccFacetList (memB nd allL allL_t allL_f Pm subXL subXL_congr subXL_zero subXL_false subXL_xs subXL_cnt cnt_split cntS_off ign_cnt)
open LibAccFacetLow (LowD)
open LibAccLowDeriv (tz0 ev_tz0)
open LibAccMaxBound (cnt)
open LibAccDegGe (rmj rmj_ne cnt_rmj)

/-- **A duplicate-free list inside a support is no longer than the support.** -/
theorem len_le_cnt (P : Nat → Bool) (n : Nat) : ∀ L : List Nat, nd L = true →
    (∀ j, memB L j = true → P j = true ∧ j < n) → L.length ≤ cnt P n
  | [], _, _ => Nat.zero_le _
  | a :: L, hnd, h => by
    have h' : (!memB L a && nd L) = true := hnd
    have na : memB L a = false := by
      cases c : memB L a
      · rfl
      · rw [c] at h'; exact Bool.noConfusion h'
    have ndL : nd L = true := by
      cases c : nd L
      · rw [c, Bool.and_false] at h'; exact Bool.noConfusion h'
      · rfl
    have ha := h a (show (Nat.beq a a || memB L a) = true by rw [LibAccSubXor.bself]; rfl)
    have ih := len_le_cnt (rmj P a) n L ndL (fun j hj => by
      have ne : j ≠ a := fun e => by rw [e, na] at hj; exact Bool.noConfusion hj
      have hjm := h j (show (Nat.beq j a || memB L j) = true by rw [hj, Bool.or_true])
      rw [rmj_ne P a j ne]; exact hjm)
    show L.length + 1 ≤ cnt P n
    rw [← cnt_rmj P a ha.1 n ha.2]
    exact Nat.succ_le_succ ih

/-- **Large gates of a second-count-bit circuit have low degree.** If an XOR of 0/1-weight MOD_3 gates on n inputs
  computes the second count bit and every gate outside q has support size at most U (U >= 2), then the XOR of the
  gates in q (the others given the zero table) has every subset XOR over U + 1 or more positions zero. -/
theorem low_deg_large (n r U : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool) (hU : 2 ≤ U)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ U) :
    LowD n r (U + 1) S (fun g => cond (q g) (t g) tz0) := by
  intro L x hnd hlt hlen
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ hU) hlen)
  have hk' : L.length = k + 3 := by rw [← hk, Nat.add_comm]
  have Z : subXL L (xsF (fun g y => ev (t g) (cntS (S g) y n)) r) x = false := by
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntB y n)) x (fun y _ => hC y)) ?_
    have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + LibAccFacetList.cntL L y := fun y => by
      rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
      exact cnt_split y n L (fun _ => true) hnd (fun j hj => ⟨rfl, hlt j hj⟩)
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + LibAccFacetList.cntL L y)) x
      (fun y _ => by rw [split y])) ?_
    rw [subXL_cnt b2f L _ x hnd (fun y y' h => cntS_off _ L y y' h n), hk']
    exact sub_b2 _ k
  rw [subXL_xs] at Z
  rw [subXL_xs]
  refine Eq.trans (xsF_congr _ _ x r (fun g hg => ?_)) Z
  show subXL L (fun y => ev (cond (q g) (t g) tz0) (cntS (S g) y n)) x = subXL L (fun y => ev (t g) (cntS (S g) y n)) x
  cases a : q g
  · show subXL L (fun y => ev tz0 (cntS (S g) y n)) x = _
    rw [subXL_congr L _ (fun _ => false) x (fun y _ => ev_tz0 _), subXL_false]
    cases b : allL (S g) L
    · obtain ⟨i, hi, hp⟩ := allL_f (S g) L b
      exact (subXL_zero _ i (fun y y' h => by rw [ign_cnt (S g) i hp y y' h n]) L hi x).symm
    · exfalso
      have le := len_le_cnt (S g) n L hnd (fun j hj => ⟨allL_t _ _ b j hj, hlt j hj⟩)
      exact Nat.not_succ_le_self U (Nat.le_trans hlen (Nat.le_trans le (hsmall g hg a)))
  · rfl

end LibAccLowDegLarge

#print axioms LibAccLowDegLarge.len_le_cnt
#print axioms LibAccLowDegLarge.low_deg_large
