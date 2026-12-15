/-
  ns/HalfGB.lean — T37 goal NS-CN1c-9e4j (3h, second part): the Gram hypothesis hG of ns/GridStepE.cn_step for
  the half-box basis. With H = (box R).filter pos, E = ns/HalfE.bE H and n = nb H fields, for all coefficients c
      sum_{k in box R} |s(c)(k)|^2 - sum_{i < n} c_i^2 >= 0.
  The box sum is split into pairs {k, -k} (ns/HalfBox.half_split), the pairs are the half box H
  (ns/BoxDelta.lsumG_filter), the pair sum is the Gram sum (ns/HalfGram.gram_eq, Good H by ns/BoxGood.half_good),
  and gsum H c >= 2 sum c_i^2 (ns/HalfSq.gram_ge) with sum c_i^2 >= 0.
    HB          the half box
    box_half    sum over the box = sum over the half box of F(k) + F(-k)
    hG_half     the statement
    half_mem, hR_half, hs_half, hdiv_half   the other basis hypotheses of cn_step (ns/HalfE) on HB R
  Lean 4 core plus ns/BoxGood. Proofs by hand.
-/
import ns.BoxGood

namespace HalfGB
open LibRat LibRing GalerkinQ FlatV DualSum BoxDelta HalfBox HalfE HalfGram HalfSq AcuteSum BoxGood

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The half box: the modes of box R whose first nonzero coordinate is positive. -/
def HB (R : Nat) : List K3 := (box R).filter pos

/-- **Sum over the box = sum over the half box of F(k) + F(-k).** -/
theorem box_half (R : Nat) (F : K3 → Q) :
    lsumK F (box R) = lsumK (fun k => A (F k) (F (kneg k))) (HB R) := by
  rw [half_split R F]
  show lsumK (fun k => if pos k = true then A (F k) (F (kneg k)) else ratR.zero) (box R)
    = lsumK (fun k => A (F k) (F (kneg k))) ((box R).filter pos)
  rw [lsumK_eq, lsumK_eq, lsumG_filter]

/-- **The Gram hypothesis for the half-box basis.** -/
theorem hG_half (R : Nat) (c : Nat → Q) :
    ratPos.nn (A (lsumK (fun k => vdot (sfield (bE (HB R)) c (nb (HB R)) k)
        (sfield (bE (HB R)) c (nb (HB R)) k)) (box R))
      (N (sumQ (fun i => M (c i) (c i)) (nb (HB R))))) := by
  have e1 : lsumK (fun k => vdot (sfield (bE (HB R)) c (nb (HB R)) k) (sfield (bE (HB R)) c (nb (HB R)) k)) (box R)
      = lsumK (fun k => vnorm2 (sfield (bE (HB R)) c (nb (HB R)) k)) (box R) :=
    lsum_congr _ _ (fun k => vdot_self _) _
  have e2 : lsumK (fun k => vnorm2 (sfield (bE (HB R)) c (nb (HB R)) k)) (box R) = lsumK (gt (HB R) c) (HB R) :=
    box_half R (fun k => vnorm2 (sfield (bE (HB R)) c (nb (HB R)) k))
  have e3 : lsumK (gt (HB R) c) (HB R) = gsum (HB R) c := gram_eq (HB R) (half_good R) c
  rw [e1, e2, e3]
  have g := gram_ge R (HB R) (fun h hh => box_mem R h (mem_filt pos h (box R) hh).1) c
  have sn : ratPos.nn (sumQ (fun i => M (c i) (c i)) (nb (HB R))) :=
    sum_nn _ _ (fun i _ => ratPos.nn_sq (c i))
  have t := ratPos.nn_add _ _ g sn
  have eq : A (A (gsum (HB R) c) (N (A (sumQ (fun i => M (c i) (c i)) (nb (HB R)))
      (sumQ (fun i => M (c i) (c i)) (nb (HB R)))))) (sumQ (fun i => M (c i) (c i)) (nb (HB R)))
      = A (gsum (HB R) c) (N (sumQ (fun i => M (c i) (c i)) (nb (HB R)))) := by lib_ring
  rw [eq] at t
  exact t

theorem half_mem (R : Nat) (h : K3) (hh : h ∈ HB R) : inBox R h = true ∧ pos h = true :=
  have r := mem_filt pos h (box R) hh
  ⟨box_mem R h r.1, r.2⟩

/-- **hR of cn_step for the half-box basis.** -/
theorem hR_half (R n : Nat) : ∀ c k, vconj (sfield (bE (HB R)) c n k) = sfield (bE (HB R)) c n (kneg k) :=
  hR_bE (HB R) (fun h hh e =>
    have m := half_mem R h hh
    pos_contra R h m.1 m.2 (by rw [← e]; exact m.2)) n

/-- **hs of cn_step for the half-box basis.** -/
theorem hs_half (R n : Nat) : ∀ c k, inBox R k = false → sfield (bE (HB R)) c n k = vz :=
  hs_bE R (HB R) (fun h hh => (half_mem R h hh).1) n

/-- **hdiv of cn_step for the half-box basis.** -/
theorem hdiv_half (R n : Nat) : ∀ c k, kdot k (sfield (bE (HB R)) c n k) = cz :=
  hdiv_bE (HB R) n

end HalfGB

#print axioms HalfGB.HB
#print axioms HalfGB.box_half
#print axioms HalfGB.hG_half
#print axioms HalfGB.half_mem
#print axioms HalfGB.hR_half
#print axioms HalfGB.hs_half
#print axioms HalfGB.hdiv_half
