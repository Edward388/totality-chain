/-
  ns/Bessel2.lean — T37 goal G795cnB2-c5 (iii) (the global Bessel inequality for the two-dimensional basis): for a
  field m that is real (m(-k) = conj m(k)), and on the box divergence free, horizontal (m_z = 0) and zero off the
  plane k_3 = 0, with E = ns/Basis2D.bE2 (H2 R) and n = nb2 (H2 R),
      sum_{q < n} (sum_{k in box R} m(k) . E_q(k))^2 >= sum_{k in box R} |m(k)|^2,
  the hypothesis hPar of ns/GridStepEIn.cn_step_in for the planar basis. As ns/BesselHalf, with ns/ModeTwo.mode_two
  per mode and the half-box sum restricted to the planar modes (m vanishes off the plane).
    bessel_list2    sum of squared dual coordinates >= sum over H of 2 |m(h)|^2
    half_planar     the half-box sum of 2 |m|^2 is the sum over H2 R
    bessel2, bessel2_q   the statement
  Lean 4 core plus ns/ModeTwo, ns/Half2GB, ns/BesselHalf. Proofs by hand.
-/
import ns.ModeTwo
import ns.Half2GB
import ns.BesselHalf

namespace Bessel2
open LibRat LibRing GalerkinQ FlatV DualSum HalfE HalfGram HalfSq HalfBox SfieldShift AcuteSum BoxGood HalfGB
  DualWv CrossBasis BoxDelta Basis2D Half2Val Half2Gram Half2Norm Half2GB ModeTwo BesselHalf

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Bessel over a list of planar modes.** -/
theorem bessel_list2 (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k))
    (hdiv : ∀ k, inBox R k = true → kdot k (m k) = cz) (hz : ∀ k, inBox R k = true → (m k).z = cz) :
    ∀ H : List K3, (∀ h, h ∈ H → inBox R h = true ∧ h.2.2 = 0) → (∀ h, h ∈ H → ¬ h = kneg h) →
    ratPos.nn (A (sumQ (fun q => M (dual (box R) m (bE2 H) q) (dual (box R) m (bE2 H) q)) (nb2 H))
      (N (lsumK (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) H)))
  | [], _, _ => by
    show ratPos.nn (A ratR.zero (N ratR.zero))
    exact nn_eq' _ _ (by lib_ring) ratPos.nn_zero
  | h :: t, hb, hn => by
    have hbh := (hb h (List.Mem.head _)).1
    have hph := (hb h (List.Mem.head _)).2
    have hnh := hn h (List.Mem.head _)
    have ih := bessel_list2 R m hreal hdiv hz t (fun k hk => hb k (List.Mem.tail _ hk))
      (fun k hk => hn k (List.Mem.tail _ hk))
    have d0 : dual (box R) m (bE2 (h :: t)) 0
        = A (vdot (m h) (kvec (spK h) c1)) (vdot (m h) (kvec (spK h) c1)) :=
      dual_wv R m hreal h hbh hnh _ _
    have d1 : dual (box R) m (bE2 (h :: t)) 1
        = A (vdot (m h) (kvec (spK h) ci)) (vdot (m h) (kvec (spK h) ci)) :=
      dual_wv R m hreal h hbh hnh _ _
    have tail : sumQ (fun i => (fun q => M (dual (box R) m (bE2 (h :: t)) q) (dual (box R) m (bE2 (h :: t)) q)) (2 + i))
          (nb2 t)
        = sumQ (fun q => M (dual (box R) m (bE2 t) q) (dual (box R) m (bE2 t) q)) (nb2 t) :=
      AcuteP.sum_congr' _ _ (nb2 t) (fun i _ => by
        show M (dual (box R) m (bE2 (h :: t)) (2 + i)) (dual (box R) m (bE2 (h :: t)) (2 + i))
          = M (dual (box R) m (bE2 t) i) (dual (box R) m (bE2 t) i)
        have e : dual (box R) m (bE2 (h :: t)) (2 + i) = dual (box R) m (bE2 t) i := by
          show lsumK (fun k => vdot (m k) (bE2 (h :: t) (2 + i) k)) (box R)
            = lsumK (fun k => vdot (m k) (bE2 t i k)) (box R)
          rw [bE2_shift]
        rw [e])
    have hs : sumQ (fun q => M (dual (box R) m (bE2 (h :: t)) q) (dual (box R) m (bE2 (h :: t)) q)) (nb2 (h :: t))
        = A (A (M (dual (box R) m (bE2 (h :: t)) 0) (dual (box R) m (bE2 (h :: t)) 0))
               (M (dual (box R) m (bE2 (h :: t)) 1) (dual (box R) m (bE2 (h :: t)) 1)))
            (sumQ (fun q => M (dual (box R) m (bE2 t) q) (dual (box R) m (bE2 t) q)) (nb2 t)) :=
      (sum_front2 _ (nb2 t)).trans (congrArg (A _) tail)
    rw [hs, d0, d1]
    have mf := mode_two R h hbh hph (m h) (hdiv h hbh) (hz h hbh)
    have t2 := ratPos.nn_add _ _ mf ih
    refine nn_eq' _ _ ?_ t2
    show _ = _
    have e : ∀ a b S T U : Q,
        A (A (A (M a a) (M b b)) T) (N (A (A S S) U))
          = A (A (A (M a a) (M b b)) (N (A S S))) (A T (N U)) :=
      fun a b S T U => by lib_ring
    exact e _ _ _ _ _

theorem np_ne (k : K3) (hp : planar k = false) : k.2.2 ≠ 0 := fun e => by
  have q : planar k = true := by
    show isZ k.2.2 = true
    rw [e]
    rfl
  rw [hp] at q
  exact Bool.noConfusion q

/-- **The half-box sum of 2 |m|^2 is the sum over the planar half box.** -/
theorem half_planar (R : Nat) (m : K3 → V) (hpl : ∀ k, inBox R k = true → k.2.2 ≠ 0 → m k = vz) :
    lsumK (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) (HB R)
      = lsumK (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) (H2 R) := by
  have c : lsumK (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) (HB R)
      = lsumK (fun a => if planar a = true then A (vnorm2 (m a)) (vnorm2 (m a)) else ratR.zero) (HB R) := by
    apply lsumK_congr_mem
    intro k hk
    cases hp : planar k with
    | true => rfl
    | false =>
      show A (vnorm2 (m k)) (vnorm2 (m k)) = ratR.zero
      rw [hpl k (half_mem R k hk).1 (np_ne k hp), vn_vz]
      lib_ring
  rw [c, lsumK_eq, lsumK_eq]
  show _ = lsumG (fun h => A (vnorm2 (m h)) (vnorm2 (m h))) ((HB R).filter planar)
  rw [lsumG_filter]

/-- **The global Bessel inequality for the planar basis.** -/
theorem bessel2 (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k))
    (hdiv : ∀ k, inBox R k = true → kdot k (m k) = cz) (hz : ∀ k, inBox R k = true → (m k).z = cz)
    (hpl : ∀ k, inBox R k = true → k.2.2 ≠ 0 → m k = vz) :
    ratPos.nn (A (sumQ (fun q => M (dual (box R) m (bE2 (H2 R)) q) (dual (box R) m (bE2 (H2 R)) q)) (nb2 (H2 R)))
      (N (lsumK (fun k => vnorm2 (m k)) (box R)))) := by
  rw [box_two R m hreal, half_planar R m hpl]
  exact bessel_list2 R m hreal hdiv hz (H2 R) (h2_mem R)
    (fun h hh e =>
      have q := half_mem R h (mem_filt planar h (HB R) hh).1
      pos_contra R h q.1 q.2 (by rw [← e]; exact q.2))

/-- **The same with qsum** (the form of hPar). -/
theorem bessel2_q (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k))
    (hdiv : ∀ k, inBox R k = true → kdot k (m k) = cz) (hz : ∀ k, inBox R k = true → (m k).z = cz)
    (hpl : ∀ k, inBox R k = true → k.2.2 ≠ 0 → m k = vz) :
    ratPos.nn (A (sumQ (fun q => M (dual (box R) m (bE2 (H2 R)) q) (dual (box R) m (bE2 (H2 R)) q)) (nb2 (H2 R)))
      (N (qsum (box R) (fun k => vnorm2 (m k))))) := by
  rw [qsum_lsum]
  exact bessel2 R m hreal hdiv hz hpl

end Bessel2

#print axioms Bessel2.bessel_list2
#print axioms Bessel2.np_ne
#print axioms Bessel2.half_planar
#print axioms Bessel2.bessel2
#print axioms Bessel2.bessel2_q
