/-
  ns/TriadSplit.lean — T37 goal G795cnB2-S6c (the split cubic bound, toward the Agmon-type exclusion of far
  midpoints): for every good state m and every shell L,
      T^2 <= 2 C_L P (V E) + 2 H_L P (P E),
  T = sum |k|^2 m_k . N(m)_k, V = sum |m_p|^2 (energy), E the enstrophy, P = sum |k|^4 |m_k|^2,
  C_L = #{p in box : |p|_inf <= L} (sum of the low indicator chi), H_L = sum of the tail weight wH L
  (<= 135/(L+1) by ns/LatTailQ.tail_box). The double sum of ns/TriadSqP splits by the indicator of p: the low part
  pairs |k|^4 |m_k|^2 chi(p) with |m_p|^2 |q|^2 |m_q|^2, the high part pairs |k|^4 |m_k|^2 wH(p) with
  |p|^4 |m_p|^2 |q|^2 |m_q|^2 (w4(p) |p|^4 >= 1); weighted Cauchy-Schwarz twice each and (x + y)^2 <= 2x^2 + 2y^2.
    Vk, chi, chi_lo, chi_hi, wH_lo, wH_hi, chi_nn, wH_nn, lsum_add, SL, SH, split_k
    ptL, ptH, outerL, outerH, sum_aC, triad_split
  Lean 4 core plus ns/LatTailQ. Proofs by hand.
-/
import ns.LatTailQ

namespace TriadSplit
open LibRat LibRing GalerkinQ FlatV Triad TriVdot Open.NS TriadSqP ModeCount

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The energy density |m_p|^2. -/
def Vk (m : K3 → V) (p : K3) : Q := vnorm2 (m p)

/-- The indicator of the low modes |p|_inf <= L. -/
def chi (L : Nat) (p : K3) : Q := cond (Nat.ble (nrm p) L) ratR.one ratR.zero

theorem chi_lo (L : Nat) (p : K3) (h : Nat.ble (nrm p) L = true) : chi L p = ratR.one := by
  unfold chi
  rw [h]
  all_goals rfl

theorem chi_hi (L : Nat) (p : K3) (h : Nat.ble (nrm p) L = false) : chi L p = ratR.zero := by
  unfold chi
  rw [h]
  all_goals rfl

theorem wH_lo (L : Nat) (p : K3) (h : Nat.ble (nrm p) L = true) : LatTailQ.wH L p = ratR.zero := by
  unfold LatTailQ.wH
  rw [h]
  all_goals rfl

theorem wH_hi (L : Nat) (p : K3) (h : Nat.ble (nrm p) L = false) : LatTailQ.wH L p = LatS.w4 p := by
  unfold LatTailQ.wH
  rw [h]
  all_goals rfl

theorem chi_nn (L : Nat) (p : K3) : ratPos.nn (chi L p) := by
  cases hb : Nat.ble (nrm p) L with
  | true =>
    rw [chi_lo L p hb]
    exact E0Bound.nn_one
  | false =>
    rw [chi_hi L p hb]
    exact ratPos.nn_zero

theorem wH_nn (L : Nat) (p : K3) : ratPos.nn (LatTailQ.wH L p) := by
  cases hb : Nat.ble (nrm p) L with
  | true =>
    rw [wH_lo L p hb]
    exact ratPos.nn_zero
  | false =>
    rw [wH_hi L p hb]
    exact w4_nn p

theorem lsum_add (f g : K3 → Q) : ∀ l : List K3, lsumK (fun k => A (f k) (g k)) l = A (lsumK f l) (lsumK g l)
  | [] => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | k :: l => by
    show A (A (f k) (g k)) (lsumK (fun k => A (f k) (g k)) l) = A (A (f k) (lsumK f l)) (A (g k) (lsumK g l))
    rw [lsum_add f g l]
    generalize lsumK f l = X
    generalize lsumK g l = Y
    lib_ring

/-- The low part of the inner sum. -/
def SL (R L : Nat) (m : K3 → V) (k : K3) : Q :=
  lsumK (fun p => M (chi L p) (M (k2 k) (term R m k p))) (box R)

/-- The high part of the inner sum. -/
def SH (R L : Nat) (m : K3 → V) (k : K3) : Q :=
  lsumK (fun p => M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p))) (box R)

theorem split_k (R L : Nat) (m : K3 → V) (k : K3) : Sk R m k = A (SL R L m k) (SH R L m k) :=
  (lsum_congr (fun p => M (k2 k) (term R m k p))
    (fun p => A (M (chi L p) (M (k2 k) (term R m k p))) (M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p))))
    (fun p => by
      show M (k2 k) (term R m k p)
        = A (M (chi L p) (M (k2 k) (term R m k p))) (M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p)))
      generalize M (k2 k) (term R m k p) = y
      generalize chi L p = c
      lib_ring) (box R)).trans
  (lsum_add (fun p => M (chi L p) (M (k2 k) (term R m k p)))
    (fun p => M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p))) (box R))

/-- **The pointwise inequality of the low part.** -/
theorem ptL (R L : Nat) (m : K3 → V) (k p : K3) :
    ratPos.nn (A (M (M (Pk m k) (chi L p)) (M (Vk m p) (Ek m (ksub k p))))
      (N (M (M (chi L p) (M (k2 k) (term R m k p))) (M (chi L p) (M (k2 k) (term R m k p)))))) := by
  have ts := TriadPt.term_sq R m k p
  have hk2 := CNEnergyBox.k2_nn k
  unfold Pk Ek Vk
  cases hb : Nat.ble (nrm p) L with
  | true =>
    rw [chi_lo L p hb]
    revert ts hk2
    generalize term R m k p = tm
    generalize k2 k = a
    generalize k2 (ksub k p) = c
    generalize vnorm2 (m k) = vk
    generalize vnorm2 (m p) = vp
    generalize vnorm2 (m (ksub k p)) = vq
    intro ts hk2
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hk2 hk2) ts)
  | false =>
    rw [chi_hi L p hb]
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero

/-- **The pointwise inequality of the high part.** -/
theorem ptH (R L : Nat) (m : K3 → V) (hg : GoodState R m) (k p : K3) :
    ratPos.nn (A (M (M (Pk m k) (LatTailQ.wH L p)) (M (Pk m p) (Ek m (ksub k p))))
      (N (M (M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p)))
        (M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p)))))) := by
  cases hb : Nat.ble (nrm p) L with
  | true =>
    rw [chi_lo L p hb, wH_lo L p hb]
    generalize M (k2 k) (term R m k p) = y
    generalize Pk m k = a
    generalize M (Pk m p) (Ek m (ksub k p)) = b
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  | false =>
    rw [chi_hi L p hb, wH_hi L p hb]
    have pb := pt_bound R m hg k p
    revert pb
    generalize M (k2 k) (term R m k p) = y
    generalize M (M (Pk m k) (LatS.w4 p)) (M (Pk m p) (Ek m (ksub k p))) = ab
    intro pb
    exact PpLip.nn_eq (by lib_ring) pb

/-- The outer Cauchy-Schwarz step of the low part. -/
theorem outerL (R L : Nat) (m : K3 → V) :
    ratPos.nn (A (M (lsumK (fun k => lsumK (fun p => M (Pk m k) (chi L p)) (box R)) (box R))
        (lsumK (fun k => lsumK (fun p => M (Vk m p) (Ek m (ksub k p))) (box R)) (box R)))
      (N (M (lsumK (SL R L m) (box R)) (lsumK (SL R L m) (box R))))) :=
  WCSq.wcs (SL R L m) (fun k => lsumK (fun p => M (Pk m k) (chi L p)) (box R))
    (fun k => lsumK (fun p => M (Vk m p) (Ek m (ksub k p))) (box R))
    (fun k => ShiftSum.lsum_nn _ (fun p => ratPos.nn_mul _ _ (pk_nn m k) (chi_nn L p)) _)
    (fun _k => ShiftSum.lsum_nn _ (fun _p => ratPos.nn_mul _ _ (CNEnergyQ.vn_nn _) (ek_nn m _)) _)
    (fun k => WCSq.wcs (fun p => M (chi L p) (M (k2 k) (term R m k p))) (fun p => M (Pk m k) (chi L p))
      (fun p => M (Vk m p) (Ek m (ksub k p)))
      (fun p => ratPos.nn_mul _ _ (pk_nn m k) (chi_nn L p))
      (fun _p => ratPos.nn_mul _ _ (CNEnergyQ.vn_nn _) (ek_nn m _))
      (fun p => ptL R L m k p) (box R)) (box R)

/-- The outer Cauchy-Schwarz step of the high part. -/
theorem outerH (R L : Nat) (m : K3 → V) (hg : GoodState R m) :
    ratPos.nn (A (M (lsumK (fun k => lsumK (fun p => M (Pk m k) (LatTailQ.wH L p)) (box R)) (box R))
        (lsumK (fun k => lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R)) (box R)))
      (N (M (lsumK (SH R L m) (box R)) (lsumK (SH R L m) (box R))))) :=
  WCSq.wcs (SH R L m) (fun k => lsumK (fun p => M (Pk m k) (LatTailQ.wH L p)) (box R))
    (fun k => lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R))
    (fun k => ShiftSum.lsum_nn _ (fun p => ratPos.nn_mul _ _ (pk_nn m k) (wH_nn L p)) _)
    (fun _k => ShiftSum.lsum_nn _ (fun p => ratPos.nn_mul _ _ (pk_nn m p) (ek_nn m _)) _)
    (fun k => WCSq.wcs (fun p => M (A ratR.one (N (chi L p))) (M (k2 k) (term R m k p)))
      (fun p => M (Pk m k) (LatTailQ.wH L p)) (fun p => M (Pk m p) (Ek m (ksub k p)))
      (fun p => ratPos.nn_mul _ _ (pk_nn m k) (wH_nn L p))
      (fun p => ratPos.nn_mul _ _ (pk_nn m p) (ek_nn m _))
      (fun p => ptH R L m hg k p) (box R)) (box R)

theorem sum_aC (m : K3 → V) (R : Nat) (w : K3 → Q) :
    lsumK (fun k => lsumK (fun p => M (Pk m k) (w p)) (box R)) (box R)
      = M (lsumK (Pk m) (box R)) (lsumK w (box R)) := by
  rw [lsum_congr _ (fun k => M (Pk m k) (lsumK w (box R)))
    (fun k => ShiftSum.lsum_mul (Pk m k) w (box R)) (box R)]
  exact lsum_mul_r (Pk m) (lsumK w (box R)) (box R)

/-- **The split cubic bound: T^2 <= 2 C_L P (V E) + 2 H_L P (P E).** -/
theorem triad_split (R L : Nat) (m : K3 → V) (hg : GoodState R m) :
    ratPos.nn (A (A (M (A ratR.one ratR.one) (M (M (lsumK (chi L) (box R)) (StretchSq.Pst R m))
        (M (lsumK (Vk m) (box R)) (enstrophy R m))))
      (M (A ratR.one ratR.one) (M (M (lsumK (LatTailQ.wH L) (box R)) (StretchSq.Pst R m))
        (M (StretchSq.Pst R m) (enstrophy R m)))))
      (N (M (StretchSq.Tst R m) (StretchSq.Tst R m)))) := by
  have oL := outerL R L m
  have oH := outerH R L m hg
  rw [sum_aC m R (chi L)] at oL
  rw [sum_aC m R (LatTailQ.wH L)] at oH
  have cL := ShiftSum.conv_le R (Vk m) (Ek m) (fun _q => CNEnergyQ.vn_nn _) (ek_nn m) (ek_supp R m hg)
  have cH := ShiftSum.conv_le R (Pk m) (Ek m) (pk_nn m) (ek_nn m) (ek_supp R m hg)
  have hC : ratPos.nn (lsumK (chi L) (box R)) := ShiftSum.lsum_nn _ (chi_nn L) _
  have hW : ratPos.nn (lsumK (LatTailQ.wH L) (box R)) := ShiftSum.lsum_nn _ (wH_nn L) _
  have hP : ratPos.nn (lsumK (Pk m) (box R)) := ShiftSum.lsum_nn _ (pk_nn m) _
  have eE : enstrophy R m = lsumK (Ek m) (box R) := FlatV.qsum_lsum _ _
  have eP : StretchSq.Pst R m = lsumK (Pk m) (box R) := rfl
  have eS : lsumK (Sk R m) (box R) = A (lsumK (SL R L m) (box R)) (lsumK (SH R L m) (box R)) :=
    (lsum_congr (Sk R m) (fun k => A (SL R L m k) (SH R L m k)) (fun k => split_k R L m k) (box R)).trans
      (lsum_add (SL R L m) (SH R L m) (box R))
  rw [t_eq R m hg, eS, eE, eP]
  revert oL oH cL cH hC hW hP
  generalize lsumK (Pk m) (box R) = P
  generalize lsumK (Ek m) (box R) = E
  generalize lsumK (chi L) (box R) = C
  generalize lsumK (LatTailQ.wH L) (box R) = H
  generalize lsumK (Vk m) (box R) = Vs
  generalize lsumK (SL R L m) (box R) = x
  generalize lsumK (SH R L m) (box R) = y
  generalize lsumK (fun k => lsumK (fun p => M (Vk m p) (Ek m (ksub k p))) (box R)) (box R) = BL
  generalize lsumK (fun k => lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R)) (box R) = BH
  intro oL oH cL cH hC hW hP
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hP hC) cL))
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) oL))
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hP hW) cH)))
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) oH))
      (ratPos.nn_sq (A x (N y))))

end TriadSplit

#print axioms TriadSplit.Vk
#print axioms TriadSplit.chi
#print axioms TriadSplit.chi_lo
#print axioms TriadSplit.chi_hi
#print axioms TriadSplit.wH_lo
#print axioms TriadSplit.wH_hi
#print axioms TriadSplit.chi_nn
#print axioms TriadSplit.wH_nn
#print axioms TriadSplit.lsum_add
#print axioms TriadSplit.SL
#print axioms TriadSplit.SH
#print axioms TriadSplit.split_k
#print axioms TriadSplit.ptL
#print axioms TriadSplit.ptH
#print axioms TriadSplit.outerL
#print axioms TriadSplit.outerH
#print axioms TriadSplit.sum_aC
#print axioms TriadSplit.triad_split
