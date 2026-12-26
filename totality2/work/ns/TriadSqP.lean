/-
  ns/TriadSqP.lean — T37 goal G795cnB2-S3e (the cubic bound TriadSq with S = 135): for every good state m,
      T^2 <= 135 E P^2,
  T = sum |k|^2 m_k . N(m)_k, E the enstrophy, P = sum |k|^4 |m_k|^2. Steps: T = -sum_k sum_p |k|^2 term(k, p)
  (ns/TriVdot.nonlin_dot, divergence freedom); each term satisfies
      (|k|^2 term)^2 <= a_kp b_kp,  a_kp = |k|^4 |m_k|^2 w4(p),  b_kp = |p|^4 |m_p|^2 |q|^2 |m_q|^2  (q = k - p)
  (ns/TriadPt.term_sq and w4(p)|p|^4 >= 1, ns/LatS.w4_ge); weighted Cauchy-Schwarz (ns/WCSq.wcs) over p and then over
  k; sum_k a = (sum w4) P <= 135 P (ns/LatS.lat_s); sum_k b <= P E (ns/ShiftSum.conv_le).
    lsum_congr_mem   congruence on the members of a list
    vz_supp          a good state vanishes off the box, so do its weighted norms
    t_eq             T = -S, S the double sum
    pt_bound         the pointwise inequality
    inner, outer     the two Cauchy-Schwarz steps
    triad_sq         TriadSq 135
    stretch_half     StretchHalf c for every c with 4 (135 c) <= 1
  Lean 4 core plus ns/TriadPt, ns/LatS, ns/WCSq, ns/ShiftSum, ns/NonlinOrth, ns/DualQuad, ns/Half2GB. Proofs by hand.
-/
import ns.TriadPt
import ns.LatS
import ns.WCSq
import ns.ShiftSum
import ns.NonlinOrth
import ns.DualQuad
import ns.Half2GB

namespace TriadSqP
open LibRat LibRing GalerkinQ FlatV Triad TriVdot Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lsum_congr_mem (f g : K3 → Q) : ∀ l : List K3, (∀ k, k ∈ l → f k = g k) → lsumK f l = lsumK g l
  | [], _ => rfl
  | k :: l, h => by
    show A (f k) (lsumK f l) = A (g k) (lsumK g l)
    rw [h k (List.Mem.head _), lsum_congr_mem f g l (fun j hj => h j (List.Mem.tail _ hj))]

/-- |k|^4 |m_k|^2. -/
def Pk (m : K3 → V) (k : K3) : Q := M (M (k2 k) (k2 k)) (vnorm2 (m k))
/-- |q|^2 |m_q|^2. -/
def Ek (m : K3 → V) (q : K3) : Q := M (k2 q) (vnorm2 (m q))
/-- The double sum S. -/
def Sk (R : Nat) (m : K3 → V) (k : K3) : Q := lsumK (fun p => M (k2 k) (term R m k p)) (box R)

theorem vn_supp (R : Nat) (m : K3 → V) (hg : GoodState R m) (q : K3) (h : inBox R q = false) :
    vnorm2 (m q) = ratR.zero := by
  rw [hg.1 q h]
  exact Half2GB.vn_vz

theorem ek_supp (R : Nat) (m : K3 → V) (hg : GoodState R m) (q : K3) (h : inBox R q = false) :
    Ek m q = ratR.zero := by
  unfold Ek
  rw [vn_supp R m hg q h]
  generalize k2 q = x
  lib_ring

theorem ek_nn (m : K3 → V) (q : K3) : ratPos.nn (Ek m q) :=
  ratPos.nn_mul _ _ (CNEnergyBox.k2_nn q) (CNEnergyQ.vn_nn _)

theorem pk_nn (m : K3 → V) (q : K3) : ratPos.nn (Pk m q) :=
  ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn q) (CNEnergyBox.k2_nn q)) (CNEnergyQ.vn_nn _)

/-- **T = -S.** -/
theorem t_eq (R : Nat) (m : K3 → V) (hg : GoodState R m) :
    StretchSq.Tst R m = N (lsumK (Sk R m) (box R)) := by
  unfold StretchSq.Tst
  rw [← NonlinOrth.lsum_neg]
  apply lsum_congr_mem
  intro k hk
  show M (k2 k) (vdot (m k) (nonlin R m k)) = N (Sk R m k)
  unfold Sk
  rw [DualQuad.vdot_comm, TriVdot.nonlin_dot R m k (hg.2.2 k (BoxGood.box_mem R k hk)),
    ShiftSum.lsum_mul (k2 k) (term R m k) (box R)]
  generalize lsumK (term R m k) (box R) = X
  generalize k2 k = c
  lib_ring

/-- **The pointwise inequality (|k|^2 term)^2 <= a b.** -/
theorem pt_bound (R : Nat) (m : K3 → V) (hg : GoodState R m) (k p : K3) :
    ratPos.nn (A (M (M (Pk m k) (LatS.w4 p)) (M (Pk m p) (Ek m (ksub k p))))
      (N (M (M (k2 k) (term R m k p)) (M (k2 k) (term R m k p))))) := by
  have ts := TriadPt.term_sq R m k p
  have hk2 := CNEnergyBox.k2_nn k
  have hY : ratPos.nn (M (M (k2 (ksub k p)) (vnorm2 (m p))) (M (vnorm2 (m (ksub k p))) (vnorm2 (m k)))) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn _) (CNEnergyQ.vn_nn _))
      (ratPos.nn_mul _ _ (CNEnergyQ.vn_nn _) (CNEnergyQ.vn_nn _))
  have first : ratPos.nn (M (A (M (LatS.w4 p) (M (k2 p) (k2 p))) (N ratR.one))
      (M (M (k2 k) (k2 k)) (M (M (k2 (ksub k p)) (vnorm2 (m p))) (M (vnorm2 (m (ksub k p))) (vnorm2 (m k)))))) := by
    cases hb : inBox R p with
    | true => exact ratPos.nn_mul _ _ (LatS.w4_ge R p hb) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hk2 hk2) hY)
    | false =>
      rw [vn_supp R m hg p hb]
      exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  unfold Pk Ek
  revert ts first hk2
  generalize term R m k p = tm
  generalize LatS.w4 p = w
  generalize k2 k = a
  generalize k2 p = b
  generalize k2 (ksub k p) = c
  generalize vnorm2 (m k) = vk
  generalize vnorm2 (m p) = vp
  generalize vnorm2 (m (ksub k p)) = vq
  intro ts hk2 first
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ first (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hk2 hk2) ts))

theorem w4_nn (p : K3) : ratPos.nn (LatS.w4 p) := ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **The inner Cauchy-Schwarz step, for one k.** -/
theorem inner (R : Nat) (m : K3 → V) (hg : GoodState R m) (k : K3) :
    ratPos.nn (A (M (lsumK (fun p => M (Pk m k) (LatS.w4 p)) (box R)) (lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R)))
      (N (M (Sk R m k) (Sk R m k)))) :=
  WCSq.wcs (fun p => M (k2 k) (term R m k p)) (fun p => M (Pk m k) (LatS.w4 p)) (fun p => M (Pk m p) (Ek m (ksub k p)))
    (fun p => ratPos.nn_mul _ _ (pk_nn m k) (w4_nn p)) (fun p => ratPos.nn_mul _ _ (pk_nn m p) (ek_nn m _))
    (fun p => pt_bound R m hg k p) (box R)

/-- **The outer Cauchy-Schwarz step.** -/
theorem outer (R : Nat) (m : K3 → V) (hg : GoodState R m) :
    ratPos.nn (A (M (lsumK (fun k => lsumK (fun p => M (Pk m k) (LatS.w4 p)) (box R)) (box R))
        (lsumK (fun k => lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R)) (box R)))
      (N (M (lsumK (Sk R m) (box R)) (lsumK (Sk R m) (box R))))) :=
  WCSq.wcs (Sk R m) (fun k => lsumK (fun p => M (Pk m k) (LatS.w4 p)) (box R))
    (fun k => lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R))
    (fun k => ShiftSum.lsum_nn _ (fun p => ratPos.nn_mul _ _ (pk_nn m k) (w4_nn p)) _)
    (fun _k => ShiftSum.lsum_nn _ (fun p => ratPos.nn_mul _ _ (pk_nn m p) (ek_nn m _)) _)
    (fun k => inner R m hg k) (box R)

theorem lsum_mul_r (f : K3 → Q) (c : Q) (l : List K3) : lsumK (fun k => M (f k) c) l = M (lsumK f l) c := by
  rw [lsum_congr (fun k => M (f k) c) (fun k => M c (f k)) (fun k => by show M (f k) c = M c (f k); generalize f k = x; lib_ring) l,
    ShiftSum.lsum_mul c f l]
  generalize lsumK f l = X
  lib_ring

theorem sum_a (m : K3 → V) (R : Nat) :
    lsumK (fun k => lsumK (fun p => M (Pk m k) (LatS.w4 p)) (box R)) (box R)
      = M (lsumK (Pk m) (box R)) (lsumK LatS.w4 (box R)) := by
  rw [lsum_congr _ (fun k => M (Pk m k) (lsumK LatS.w4 (box R)))
    (fun k => ShiftSum.lsum_mul (Pk m k) LatS.w4 (box R)) (box R)]
  exact lsum_mul_r (Pk m) (lsumK LatS.w4 (box R)) (box R)

/-- **TriadSq with S = 135.** -/
theorem triad_sq : StretchSq.TriadSq (castN ratR 135) := by
  intro R m hg
  have o := outer R m hg
  rw [sum_a m R] at o
  have cv := ShiftSum.conv_le R (Pk m) (Ek m) (pk_nn m) (ek_nn m) (ek_supp R m hg)
  have ls := LatS.lat_s R
  have hW : ratPos.nn (lsumK LatS.w4 (box R)) := ShiftSum.lsum_nn _ w4_nn _
  have hP : ratPos.nn (lsumK (Pk m) (box R)) := ShiftSum.lsum_nn _ (pk_nn m) _
  have hE : ratPos.nn (lsumK (Ek m) (box R)) := ShiftSum.lsum_nn _ (ek_nn m) _
  have eE : enstrophy R m = lsumK (Ek m) (box R) := FlatV.qsum_lsum _ _
  have eP : StretchSq.Pst R m = lsumK (Pk m) (box R) := rfl
  rw [t_eq R m hg, eE, eP]
  revert o cv ls hW hP hE
  generalize lsumK (Pk m) (box R) = P
  generalize lsumK (Ek m) (box R) = E
  generalize lsumK LatS.w4 (box R) = W
  generalize lsumK (Sk R m) (box R) = S
  generalize lsumK (fun k => lsumK (fun p => M (Pk m p) (Ek m (ksub k p))) (box R)) (box R) = B
  generalize castN ratR 135 = C
  intro o cv ls hW hP hE
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ls (ratPos.nn_mul _ _ hE (ratPos.nn_mul _ _ hP hP)))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hW hP) cv)) o)

/-- **StretchHalf c for every c with 4 (135 c) <= 1.** -/
theorem stretch_half (c : Q) (h4 : ratPos.nn (A ratR.one (N (StretchSq.X4 (M (castN ratR 135) c))))) :
    EnstStep3.StretchHalf c :=
  StretchSq.stretch_of_sq (castN ratR 135) c (RatModel.nn_cast ratR RatModel.ratOrd.toCone 135) h4 triad_sq

end TriadSqP

#print axioms TriadSqP.lsum_congr_mem
#print axioms TriadSqP.Pk
#print axioms TriadSqP.Ek
#print axioms TriadSqP.Sk
#print axioms TriadSqP.vn_supp
#print axioms TriadSqP.ek_supp
#print axioms TriadSqP.ek_nn
#print axioms TriadSqP.pk_nn
#print axioms TriadSqP.t_eq
#print axioms TriadSqP.pt_bound
#print axioms TriadSqP.w4_nn
#print axioms TriadSqP.inner
#print axioms TriadSqP.outer
#print axioms TriadSqP.lsum_mul_r
#print axioms TriadSqP.sum_a
#print axioms TriadSqP.triad_sq
#print axioms TriadSqP.stretch_half
