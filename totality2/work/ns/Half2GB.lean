/-
  ns/Half2GB.lean — T37 goal G795cnB2-c5 (i) (the Gram hypothesis hG for the two-dimensional basis): with
  H2 R = the planar modes (k_3 = 0) of the half box ns/HalfGB.HB R, E = ns/Basis2D.bE2 (H2 R), n = nb2 (H2 R),
      sum_{k in box R} |s(c)(k)|^2 - sum_{i < n} c_i^2 >= 0.
  The box sum is the half-box pair sum (ns/HalfGB.box_half); on non-planar half-box modes the pair vanishes, so it is
  the sum over H2 R (ns/BoxDelta.lsumG_filter), which is gsum2 (ns/Half2Gram.gram2_eq, Good by good_filt) and at
  least twice the squares (ns/Half2Norm.gram2_ge).
    isZ, isZ_eq, planar, H2, neg_planar     planar modes
    good_filt                               a filter of a good list is good
    off_np, pair_np                         the pair vanishes on non-planar modes
    h2_mem, hG2                             the statement
  Lean 4 core plus ns/Half2Norm, ns/HalfGB. Proofs by hand.
-/
import ns.Half2Norm
import ns.HalfGB

namespace Half2GB
open LibRat LibRing GalerkinQ FlatV DualSum BoxDelta HalfBox HalfE HalfGram HalfSq AcuteSum BoxGood HalfGB
  Basis2D Half2Val Half2Gram Half2Norm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Zero test on integers by pattern matching. -/
def isZ : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_ + 1) => false
  | .negSucc _ => false

theorem isZ_eq : ∀ z : Int, isZ z = true → z = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

/-- The planar modes: third coordinate zero. -/
def planar (k : K3) : Bool := isZ k.2.2

/-- The planar half box. -/
def H2 (R : Nat) : List K3 := (HB R).filter planar

theorem neg_planar (k : K3) (hk : planar k = true) : planar (kneg k) = true := by
  show isZ (-k.2.2) = true
  rw [isZ_eq k.2.2 hk]
  rfl

/-- **A filter of a good list is good.** -/
theorem good_filt (p : K3 → Bool) : ∀ H : List K3, Good H → Good (H.filter p)
  | [], _ => trivial
  | h :: t, ⟨hd, hh, ht⟩ => by
    show Good (match p h with | true => h :: t.filter p | false => t.filter p)
    cases p h with
    | true =>
      exact ⟨fun k hk => hd k (mem_filt p k t hk).1, hh, good_filt p t ht⟩
    | false => exact good_filt p t ht

theorem off_np (R : Nat) (k : K3) (hk : planar k = false) :
    ∀ h', h' ∈ H2 R → (k = h' → False) ∧ (k = kneg h' → False) := fun h' hm =>
  have hp : planar h' = true := (mem_filt planar h' (HB R) hm).2
  ⟨fun e => by
    rw [e, hp] at hk
    exact Bool.noConfusion hk,
   fun e => by
    rw [e, neg_planar h' hp] at hk
    exact Bool.noConfusion hk⟩

theorem vn_vz : vnorm2 vz = ratR.zero := by
  show A (A (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)) (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)))
    (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)) = ratR.zero
  lib_ring

/-- **On a non-planar mode the pair vanishes.** -/
theorem pair_np (R : Nat) (c : Nat → Q) (k : K3) (hk : planar k = false) : gt2 (H2 R) c k = ratR.zero := by
  have o1 := off_np R k hk
  have o2 : ∀ h', h' ∈ H2 R → (kneg k = h' → False) ∧ (kneg k = kneg h' → False) := fun h' hm =>
    ⟨fun e => (o1 h' hm).2 (by rw [← e, kneg_kneg]), fun e => (o1 h' hm).1 (kneg_inj k h' e)⟩
  show A (vnorm2 (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k)) (vnorm2 (sfield (bE2 (H2 R)) c (nb2 (H2 R)) (kneg k)))
    = ratR.zero
  rw [s_off2 k (H2 R) o1, s_off2 (kneg k) (H2 R) o2, vn_vz]
  lib_ring

theorem h2_mem (R : Nat) (h : K3) (hm : h ∈ H2 R) : inBox R h = true ∧ h.2.2 = 0 :=
  have r := mem_filt planar h (HB R) hm
  ⟨(half_mem R h r.1).1, isZ_eq h.2.2 r.2⟩

/-- **The Gram hypothesis for the planar half-box basis.** -/
theorem hG2 (R : Nat) (c : Nat → Q) :
    ratPos.nn (A (lsumK (fun k => vdot (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k)
        (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k)) (box R))
      (N (sumQ (fun i => M (c i) (c i)) (nb2 (H2 R))))) := by
  have e1 : lsumK (fun k => vdot (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k) (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k)) (box R)
      = lsumK (fun k => vnorm2 (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k)) (box R) :=
    lsum_congr _ _ (fun k => vdot_self _) _
  have e2 : lsumK (fun k => vnorm2 (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k)) (box R) = lsumK (gt2 (H2 R) c) (HB R) :=
    box_half R (fun k => vnorm2 (sfield (bE2 (H2 R)) c (nb2 (H2 R)) k))
  have e3 : lsumK (gt2 (H2 R) c) (HB R) = lsumK (gt2 (H2 R) c) (H2 R) := by
    have m : lsumK (gt2 (H2 R) c) (HB R)
        = lsumK (fun a => if planar a = true then gt2 (H2 R) c a else ratR.zero) (HB R) := by
      apply lsumK_congr_mem
      intro k _
      cases hp : planar k with
      | true => rfl
      | false => exact pair_np R c k hp
    rw [m, lsumK_eq, lsumK_eq]
    show _ = lsumG (gt2 (H2 R) c) ((HB R).filter planar)
    rw [lsumG_filter]
  have e4 : lsumK (gt2 (H2 R) c) (H2 R) = gsum2 (H2 R) c := gram2_eq (H2 R) (good_filt planar _ (half_good R)) c
  rw [e1, e2, e3, e4]
  have g := gram2_ge R (H2 R) (h2_mem R) c
  have sn : ratPos.nn (sumQ (fun i => M (c i) (c i)) (nb2 (H2 R))) :=
    sum_nn _ _ (fun i _ => ratPos.nn_sq (c i))
  have t := ratPos.nn_add _ _ g sn
  have eq : A (A (gsum2 (H2 R) c) (N (A (sumQ (fun i => M (c i) (c i)) (nb2 (H2 R)))
      (sumQ (fun i => M (c i) (c i)) (nb2 (H2 R)))))) (sumQ (fun i => M (c i) (c i)) (nb2 (H2 R)))
      = A (gsum2 (H2 R) c) (N (sumQ (fun i => M (c i) (c i)) (nb2 (H2 R)))) := by lib_ring
  rw [eq] at t
  exact t

end Half2GB

#print axioms Half2GB.isZ
#print axioms Half2GB.isZ_eq
#print axioms Half2GB.planar
#print axioms Half2GB.H2
#print axioms Half2GB.neg_planar
#print axioms Half2GB.good_filt
#print axioms Half2GB.off_np
#print axioms Half2GB.vn_vz
#print axioms Half2GB.pair_np
#print axioms Half2GB.h2_mem
#print axioms Half2GB.hG2
