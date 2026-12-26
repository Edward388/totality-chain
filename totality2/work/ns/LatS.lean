/-
  ns/LatS.lean — T37 goal G795cnB2-S3d (the lattice sum of the stretching bound): with the weight
  w4 p = |p|_inf^(-4),
      sum over p in box R of w4 p <= 135     uniformly in R            (lat_s)
      w4 p |p|^4 >= 1                        for every box mode        (w4_ge)
  from ns/LatticeBound.lattice_bound (Abel summation over the sup-norm shells), the distinctness of the box
  (ns/BoxPw.box_pw) and |p|_inf^2 <= |p|^2 (ns/NormCompare.nrm_le_dot). This is the weight of the inner weighted
  Cauchy-Schwarz in the cubic bound TriadSq (S = 135).
    castZ_qI, k2_dot   the cast of an integer and |p|^2 as the dot product of ns/NormCompare
    mx_le, z_of_le0    sup norms
    nrm_le, nrm_pos    1 <= |p|_inf <= R on the box
    lsumK_norms        sums over the sup norms of a mode list
    w4, lat_s, w_core, w4_ge
  Lean 4 core plus ns/BoxPw, ns/LatticeBound, ns/NormCompare, ns/ForceUniform, ns/EnstLocal, ns/StretchSq.
  Proofs by hand.
-/
import ns.BoxPw
import ns.LatticeBound
import ns.NormCompare
import ns.ForceUniform
import ns.EnstLocal
import ns.StretchSq
import ns.Enst2DBound
import ns.ProjBd

namespace LatS
open LibRat LibRing GalerkinQ FlatV NSChain ModeCount

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem castZ_qI : ∀ z : Int, castZ ratR z = qI z
  | .ofNat n => Enst2DBound.castN_qI n
  | .negSucc n => by
    show N (castN ratR (n + 1)) = qI (-(Int.ofNat (n + 1)))
    rw [Enst2DBound.castN_qI (n + 1), Triad.qI_neg]
    rfl

theorem k2_dot (k : K3) :
    FourierGalerkin.dot3 ratR (NormCompare.kvec ratR k) (NormCompare.kvec ratR k) = k2 k := by
  show A (A (M (castZ ratR k.1) (castZ ratR k.1)) (M (castZ ratR k.2.1) (castZ ratR k.2.1)))
    (M (castZ ratR k.2.2) (castZ ratR k.2.2)) = k2 k
  rw [castZ_qI k.1, castZ_qI k.2.1, castZ_qI k.2.2, ProjBd.k2_eq]

theorem mx_le (a b c : Nat) (ha : a ≤ c) (hb : b ≤ c) : mx a b ≤ c := by
  show cond (Nat.ble a b) b a ≤ c
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

theorem z_of_le0 : ∀ n : Nat, n ≤ 0 → n = 0
  | 0, _ => rfl
  | n + 1, h => absurd h (Nat.not_succ_le_zero n)

theorem nrm_le (R : Nat) (p : K3) (h : inBox R p = true) : nrm p ≤ R :=
  have hb := BoxDelta.box_abs R p h
  mx_le _ _ _ hb.1 (mx_le _ _ _ hb.2.1 hb.2.2)

theorem nrm_pos (R : Nat) (p : K3) (h : inBox R p = true) : 1 ≤ nrm p := by
  have hz := (BoxDelta.and_t h).2
  cases hn : nrm p with
  | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
  | zero =>
    have l1 : p.1.natAbs ≤ nrm p := le_mx_left _ _
    have l2 : p.2.1.natAbs ≤ nrm p := Nat.le_trans (le_mx_left _ _) (le_mx_right _ _)
    have l3 : p.2.2.natAbs ≤ nrm p := Nat.le_trans (le_mx_right _ _) (le_mx_right _ _)
    rw [hn] at l1 l2 l3
    have hz' : (p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs != 0) = true := hz
    rw [z_of_le0 _ l1, z_of_le0 _ l2, z_of_le0 _ l3] at hz'
    have f : ((0 : Nat) + 0 + 0 != 0) = false := rfl
    rw [f] at hz'
    exact Bool.noConfusion hz'

theorem lsumK_norms (g : Nat → Q) : ∀ l : List K3, lsumK (fun p => g (nrm p)) l = AbelCount.lsumN ratR g (norms l)
  | [] => rfl
  | k :: l => by
    show A (g (nrm k)) (lsumK (fun p => g (nrm p)) l) = A (g (nrm k)) (AbelCount.lsumN ratR g (norms l))
    rw [lsumK_norms g l]

/-- The weight |p|_inf^(-4). -/
def w4 (p : K3) : Q := LatticeSum.f4 ratR invQ (nrm p)

theorem mul_inv : ∀ y : Q, y ≠ ratR.zero → ratR.mul y (invQ y) = ratR.one := fun y hy => mul_invQ y hy

/-- **The lattice sum over the box is at most 135, uniformly in R.** -/
theorem lat_s (R : Nat) : ratPos.nn (A (castN ratR 135) (N (lsumK w4 (box R)))) := by
  unfold w4
  rw [lsumK_norms (LatticeSum.f4 ratR invQ) (box R)]
  exact StretchSq.nn_of_le _ _ (LatticeBound.lattice_bound ratR RatModel.ratOrd invQ mul_inv Enst2DBound.one_ne
    (box R) (BoxPw.box_pw R) (fun k hk => nrm_pos R k (BoxGood.box_mem R k hk)) R
    (fun k hk => Nat.le_succ_of_le (nrm_le R k (BoxGood.box_mem R k hk))))

theorem w_core (n iv K2 : Q) (hni : M n iv = ratR.one) (hd : ratPos.nn (A (M K2 K2) (N (M (M n n) (M n n))))) :
    ratPos.nn (A (M (M (M iv iv) (M iv iv)) (M K2 K2)) (N ratR.one)) := by
  have e : A (M (M (M iv iv) (M iv iv)) (M K2 K2)) (N ratR.one)
      = A (M (M (M iv iv) (M iv iv)) (A (M K2 K2) (N (M (M n n) (M n n)))))
          (A (M (M (M n iv) (M n iv)) (M (M n iv) (M n iv))) (N ratR.one)) := by
    lib_ring
  rw [e, hni]
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ (ratPos.nn_sq (M iv iv)) hd)

/-- **w4 p |p|^4 >= 1 on the box.** -/
theorem w4_ge (R : Nat) (p : K3) (h : inBox R p = true) :
    ratPos.nn (A (M (w4 p) (M (k2 p) (k2 p))) (N ratR.one)) := by
  have hni : M (castN ratR (nrm p)) (invQ (castN ratR (nrm p))) = ratR.one :=
    ForceUniform.inv_cast ratR RatModel.ratOrd invQ mul_inv Enst2DBound.one_ne (nrm p) (nrm_pos R p h)
  have hd0 := NormCompare.nrm_le_dot ratR RatModel.ratOrd.toCone p
  rw [k2_dot p] at hd0
  have hd1 := EnstLocal.sq_mono ratR RatModel.ratOrd _ _ (ratPos.nn_sq _) (CNEnergyBox.k2_nn p) hd0
  exact w_core (castN ratR (nrm p)) (invQ (castN ratR (nrm p))) (k2 p) hni (StretchSq.nn_of_le _ _ hd1)

end LatS

#print axioms LatS.castZ_qI
#print axioms LatS.k2_dot
#print axioms LatS.mx_le
#print axioms LatS.z_of_le0
#print axioms LatS.nrm_le
#print axioms LatS.nrm_pos
#print axioms LatS.lsumK_norms
#print axioms LatS.w4
#print axioms LatS.mul_inv
#print axioms LatS.lat_s
#print axioms LatS.w_core
#print axioms LatS.w4_ge
