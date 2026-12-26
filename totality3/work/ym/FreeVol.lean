/-
  ym/FreeVol — T45, CL1-b3 and CL3: the partition function of a closed box and of the box with all sides doubled.
    nxt      one step of the chain of squares with constants
    vol_up   Z(2L) ≤ Z(L)^16 on every box L^4 with L = sd n, at every coupling (reflection positivity, four doublings)
    vol_low  **Z(L)^16 ≤ 1.0076 Z(2L) on a box in the closed state**
    vol_all  **if one box has loss at most 1.017, both hold on all boxes of side 2^(j + 7 + i)**
  So the free energy per site of the box L^4 changes by at most log(1.0076)/(2L)^4 when the sides are doubled, for all L from some size
  on, at every coupling where some box closes; by ym/RateLoc.one_small' this is a theorem for small β.  All inequalities are in the
  limit of the truncation.  Lean 4 core only, no axioms.
-/
import ym.StepAny

namespace FreeVol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open TwistBox (St)
open LossSplit (hb fb)
open LossGap (Lo Up)
open LossSide (tb h1 h2 s1 s2 rev)
open LossFall (Ls)

theorem nb_sq (a : Sq) (h : Nb a) : Nb (sq a) := ⟨bd_mul _ _ h.bd h.bd, fun m => ratO.mul_nonneg _ _ (h.nn m) (h.nn m)⟩

/-- **one step of the chain** -/
theorem nxt (X Y Z : Sq) (c d : Q) (hX : Nb X) (hY : Nb Y) (hc : ratO.le ratR.zero c) (h : Le X (cm c Y)) (k : Le (sq Y) (cm d Z)) :
    Le (sq X) (cm (ratR.mul (ratR.mul c c) d) Z) :=
  le_tran _ _ _ (sq_le _ _ hX (nb_cm c hc Y hY) h)
    (le_cg _ _ _ _ (fun m => (sq_cm c Y m).symm) (fun m => cm_cm _ _ Z m) (cm_le (ratR.mul c c) (ratO.mul_nonneg _ _ hc hc) _ _ k))

theorem one_cm (a b : Sq) (h : Le (cm ratR.one a) b) : Le a b := le_cg _ _ _ _ (fun m => ratR.one_mul (a m)) (fun _ => rfl) h

section
variable (g : Q) (hg : ratO.le ratR.zero g) (n : Nat)
include hg

theorem nbF (s : St) (hs : Big s) : Nb (PF s F0 (b2 g)) := pf_nb s hs F0 (b2 g) (b2_nn g hg)

theorem nb0 : Nb (PF (fb n) F0 (b2 g)) := nbF g hg _ ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩

/-- the last doubling -/
theorem last_up : Le (PF (fb n) F0 (b2 g)) (sq (PF (hb n) F0 (b2 g))) :=
  le_cg _ _ _ _ (fun _ => rfl) (fun m => congrArg (fun t => ratR.mul t t) (rev (sd n) (sd n) (sd n) (hd n) _ m)) (dbl0 g hg (sd n, sd n, sd n) n)

/-- **the doubled box from above** -/
theorem vol_up : Le (PF (fb (dd n)) F0 (b2 g)) (sq (sq (sq (sq (PF (fb n) F0 (b2 g)))))) := by
  obtain ⟨a1, a2, a3⟩ := SideIff.lows g hg n
  have b0 := nb0 g hg n
  have b1 := nbF g hg (h1 n) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have b2 := nbF g hg (h2 n) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have b3 := nbF g hg (hb (dd n)) ⟨hd_big _, sd_big _, sd_big _, sd_big _⟩
  have c1 := one_cm _ _ a1
  have c2 := one_cm _ _ a2
  have c3 := one_cm _ _ a3
  have d1 := sq_le _ _ b3 (nb_sq _ b2) c3
  have d2 := sq_le _ _ (nb_sq _ b2) (nb_sq _ (nb_sq _ b1)) (sq_le _ _ b2 (nb_sq _ b1) c2)
  have d3 := sq_le _ _ (nb_sq _ (nb_sq _ b1)) (nb_sq _ (nb_sq _ (nb_sq _ b0))) (sq_le _ _ (nb_sq _ b1) (nb_sq _ (nb_sq _ b0)) (sq_le _ _ b1 (nb_sq _ b0) c1))
  exact le_tran _ _ _ (last_up g hg (dd n)) (le_tran _ _ _ d1 (le_tran _ _ _ d2 d3))

/-- **the doubled box from below** -/
theorem vol_low (h : Start g (n, n, n, n)) : Le (sq (sq (sq (sq (PF (fb n) F0 (b2 g)))))) (cm (l 10076) (PF (fb (dd n)) F0 (b2 g))) := by
  obtain ⟨a0, a1, a2, a3⟩ := SideIff.steps g hg n h
  have b0 := nb_sq _ (nb0 g hg n)
  have b1 := nbF g hg (tb n) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have b2 := nbF g hg (s1 n) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have b3 := nbF g hg (s2 n) ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩
  have p1 : ratO.le ratR.zero (l 10001) := le_dec .z (.l 10001) (by decide +kernel)
  have p2 : ratO.le ratR.zero (l 10003) := le_dec .z (.l 10003) (by decide +kernel)
  have p3 : ratO.le ratR.zero (l 10009) := le_dec .z (.l 10009) (by decide +kernel)
  have q1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p1 p1) p2
  have q2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ q1 q1) p3
  have e1 := nxt _ _ _ _ _ b0 b1 p1 a0 a1
  have e2 := nxt _ _ _ _ _ (nb_sq _ b0) b2 q1 e1 a2
  have e3 := nxt _ _ _ _ _ (nb_sq _ (nb_sq _ b0)) b3 q2 e2 a3
  refine le_tran _ _ _ e3 (cm_mono _ _ ?_ _ (nb0 g hg (dd n)))
  exact le_dec (.mul (.mul (.mul (.mul (.mul (.mul (.l 10001) (.l 10001)) (.l 10003)) (.mul (.mul (.l 10001) (.l 10001)) (.l 10003))) (.l 10009))
    (.mul (.mul (.mul (.mul (.l 10001) (.l 10001)) (.l 10003)) (.mul (.mul (.l 10001) (.l 10001)) (.l 10003))) (.l 10009))) (.l 10037)) (.l 10076) (by decide +kernel)

/-- **all larger boxes** -/
theorem vol_all (j : Nat) (h : Ls g j (l 10170)) (i : Nat) : ∃ r, sd r = 2 ^ (j + 2 + 5 + i) ∧
    Le (PF (fb (dd r)) F0 (b2 g)) (sq (sq (sq (sq (PF (fb r) F0 (b2 g)))))) ∧ Le (sq (sq (sq (sq (PF (fb r) F0 (b2 g)))))) (cm (l 10076) (PF (fb (dd r)) F0 (b2 g))) := by
  obtain ⟨n0, e, o⟩ := BandReach.one_of_ls g j h
  have s := all_box g hg _ (FallIff.one_sym g hg n0 o) i
  rw [it_eq] at s
  exact ⟨_, sd_pow (ClosedCyc.dn n0 5) (j + 2 + 5) (sd_pow n0 (j + 2) e 5) i, vol_up g hg _, vol_low g hg _ s⟩

end

end FreeVol

#print axioms FreeVol.nxt
#print axioms FreeVol.last_up
#print axioms FreeVol.vol_up
#print axioms FreeVol.vol_low
#print axioms FreeVol.vol_all
