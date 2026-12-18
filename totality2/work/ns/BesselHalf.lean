/-
  ns/BesselHalf.lean — T37 goal NS-CN1c-9e4j (3i4) (the global Bessel inequality for the half-box basis): for a
  field m that is real (m(-k) = conj m(k)) and divergence free on the box (k . m(k) = 0 for k in box R), with H = HB R, E = bE H and
  n = nb H,
      sum_{q < n} (sum_{k in box R} m(k) . E_q(k))^2 >= sum_{k in box R} |m(k)|^2,
  the hypothesis hPar of ns/GridStepE.cn_step for m = mfield (once mfield is real and divergence free).
  Induction on the list of modes: the four dual coordinates of the head mode h are 2 (m(h) . c e)
  (ns/DualWv.dual_wv), their squares sum to at least 2 |m(h)|^2 (ns/ModeFour.mode_four), the rest is the tail
  (ns/SfieldShift.bE_shift, ns/HalfSq.sum_front4); and sum over the box of |m|^2 = sum over H of 2 |m(h)|^2
  (ns/HalfGB.box_half, reality).
    nn_eq'          rewriting inside nn
    bessel_list     sum of squared dual coordinates >= sum over H of 2 |m(h)|^2
    box_two         sum over the box of |m|^2 = sum over HB R of 2 |m(h)|^2
    bessel_half     the statement
    bessel_half_q   the same with qsum (the form of hPar)
  Lean 4 core plus ns/ModeFour, ns/HalfGB. Proofs by hand.
-/
import ns.ModeFour
import ns.HalfGB

namespace BesselHalf
open LibRat LibRing GalerkinQ FlatV DualSum HalfE HalfGram HalfSq HalfBox HalfVal SfieldShift AcuteSum BoxGood HalfGB
  DualWv ModeFour CrossBasis

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq' (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **Bessel over a list of modes.** -/
theorem bessel_list (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k)) (hdiv : ∀ k, inBox R k = true → kdot k (m k) = cz) :
    ∀ H : List K3, (∀ h, h ∈ H → inBox R h = true) → (∀ h, h ∈ H → ¬ h = kneg h) →
    ratPos.nn (A (sumQ (fun q => M (dual (box R) m (bE H) q) (dual (box R) m (bE H) q)) (nb H))
      (N (lsumK (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) H)))
  | [], _, _ => by
    show ratPos.nn (A ratR.zero (N ratR.zero))
    exact nn_eq' _ _ (by lib_ring) ratPos.nn_zero
  | h :: t, hb, hn => by
    have hbh := hb h (List.Mem.head _)
    have hnh := hn h (List.Mem.head _)
    have ih := bessel_list R m hreal hdiv t (fun k hk => hb k (List.Mem.tail _ hk)) (fun k hk => hn k (List.Mem.tail _ hk))
    have d0 : dual (box R) m (bE (h :: t)) 0
        = A (vdot (m h) (kvec (HalfBasis.e1 h) c1)) (vdot (m h) (kvec (HalfBasis.e1 h) c1)) :=
      dual_wv R m hreal h hbh hnh _ _
    have d1 : dual (box R) m (bE (h :: t)) 1
        = A (vdot (m h) (kvec (HalfBasis.e1 h) ci)) (vdot (m h) (kvec (HalfBasis.e1 h) ci)) :=
      dual_wv R m hreal h hbh hnh _ _
    have d2 : dual (box R) m (bE (h :: t)) 2
        = A (vdot (m h) (kvec (crossI h (HalfBasis.e1 h)) c1)) (vdot (m h) (kvec (crossI h (HalfBasis.e1 h)) c1)) :=
      dual_wv R m hreal h hbh hnh _ _
    have d3 : dual (box R) m (bE (h :: t)) 3
        = A (vdot (m h) (kvec (crossI h (HalfBasis.e1 h)) ci)) (vdot (m h) (kvec (crossI h (HalfBasis.e1 h)) ci)) :=
      dual_wv R m hreal h hbh hnh _ _
    have tail : sumQ (fun i => (fun q => M (dual (box R) m (bE (h :: t)) q) (dual (box R) m (bE (h :: t)) q)) (4 + i)) (nb t)
        = sumQ (fun q => M (dual (box R) m (bE t) q) (dual (box R) m (bE t) q)) (nb t) :=
      AcuteP.sum_congr' _ _ (nb t) (fun i _ => by
        show M (dual (box R) m (bE (h :: t)) (4 + i)) (dual (box R) m (bE (h :: t)) (4 + i))
          = M (dual (box R) m (bE t) i) (dual (box R) m (bE t) i)
        have e : dual (box R) m (bE (h :: t)) (4 + i) = dual (box R) m (bE t) i := by
          show lsumK (fun k => vdot (m k) (bE (h :: t) (4 + i) k)) (box R)
            = lsumK (fun k => vdot (m k) (bE t i k)) (box R)
          rw [bE_shift]
        rw [e])
    have hs : sumQ (fun q => M (dual (box R) m (bE (h :: t)) q) (dual (box R) m (bE (h :: t)) q)) (nb (h :: t))
        = A (A (A (M (dual (box R) m (bE (h :: t)) 0) (dual (box R) m (bE (h :: t)) 0))
                  (M (dual (box R) m (bE (h :: t)) 1) (dual (box R) m (bE (h :: t)) 1)))
               (A (M (dual (box R) m (bE (h :: t)) 2) (dual (box R) m (bE (h :: t)) 2))
                  (M (dual (box R) m (bE (h :: t)) 3) (dual (box R) m (bE (h :: t)) 3))))
            (sumQ (fun q => M (dual (box R) m (bE t) q) (dual (box R) m (bE t) q)) (nb t)) :=
      (sum_front4 _ (nb t)).trans (congrArg (A _) tail)
    rw [hs, d0, d1, d2, d3]
    have mf := mode_four R h hbh (m h) (hdiv h hbh)
    have t2 := ratPos.nn_add _ _ mf ih
    refine nn_eq' _ _ ?_ t2
    show _ = _
    have e : ∀ a b c d S T U : Q,
        A (A (A (A (M a a) (M b b)) (A (M c c) (M d d))) T) (N (A (A S S) U))
          = A (A (A (A (M a a) (M b b)) (A (M c c) (M d d))) (N (A S S))) (A T (N U)) :=
      fun a b c d S T U => by lib_ring
    exact e _ _ _ _ _ _ _

/-- **The box sum of |m|^2 is twice the half-box sum** (m real). -/
theorem box_two (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k)) :
    lsumK (fun k => vnorm2 (m k)) (box R) = lsumK (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) (HB R) := by
  rw [box_half R (fun k => vnorm2 (m k))]
  exact lsum_congr _ _ (fun k => by
    show A (vnorm2 (m k)) (vnorm2 (m (kneg k))) = A (vnorm2 (m k)) (vnorm2 (m k))
    rw [← hreal k, vnorm2_conj]) _

/-- **The global Bessel inequality for the half-box basis.** -/
theorem bessel_half (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k)) (hdiv : ∀ k, inBox R k = true → kdot k (m k) = cz) :
    ratPos.nn (A (sumQ (fun q => M (dual (box R) m (bE (HB R)) q) (dual (box R) m (bE (HB R)) q)) (nb (HB R)))
      (N (lsumK (fun k => vnorm2 (m k)) (box R)))) := by
  rw [box_two R m hreal]
  exact bessel_list R m hreal hdiv (HB R) (fun h hh => (half_mem R h hh).1)
    (fun h hh e => have q := half_mem R h hh
      pos_contra R h q.1 q.2 (by rw [← e]; exact q.2))

/-- **The same with qsum** (the form of the hypothesis hPar of ns/GridStepE.cn_step). -/
theorem bessel_half_q (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k)) (hdiv : ∀ k, inBox R k = true → kdot k (m k) = cz) :
    ratPos.nn (A (sumQ (fun q => M (dual (box R) m (bE (HB R)) q) (dual (box R) m (bE (HB R)) q)) (nb (HB R)))
      (N (qsum (box R) (fun k => vnorm2 (m k))))) := by
  rw [qsum_lsum]
  exact bessel_half R m hreal hdiv

end BesselHalf

#print axioms BesselHalf.nn_eq'
#print axioms BesselHalf.bessel_list
#print axioms BesselHalf.box_two
#print axioms BesselHalf.bessel_half
#print axioms BesselHalf.bessel_half_q
