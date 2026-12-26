/-
  ym/LocIns — T45, CL3, local observables, step 1: the insertion of any kernel that spans several time steps.
  V is the symmetric step kernel on slices of S links and W any kernel with |W| ≤ V^(m+1) pointwise, m + 1 the number of time steps on
  which the observable lives; W need not be symmetric.
    Sw         the mean of W and its transpose: symmetric (sw_sy), with the same bound (sw_dom)
    sw_tr      **its trace against a symmetric kernel is that of W**
    kp_kp      the powers of V^(m+1) are powers of V, with n + 1 blocks of m + 1 steps (kx)
    loc_bd     **with N_n and Z_n the insertion of W and the trace in n + 1 blocks, T = 2^(j+2) blocks and D = N_T Z_T − N_(2T):
               D^(T/2) ≤ Z_(T/2)² Z_T³ (Z_T² − Z_(2T))^(T/2 − 2)**
  So the change of the mean of any observable bounded by 1 on finitely many time steps is bounded as that of a time plaquette
  (ym/InsPow), with no constant depending on the slice.  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.InsPow

namespace LocIns

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab)
open GramCorr (int_l)
open WedgeLoss (hf hf_id)
open OpPow (Dom)
open LinkIntegral (pwR)
open StepPair (hf_nn tr_two tr_cyc)
open WedgeConv

section
variable (S : Nat)

/-- the transposed kernel -/
def Tp (W : MP) : MP := pk S 2 1 0 W

theorem tp_val (W : MP) (x y : Cf) (hx : x.length = S) (hy : y.length = S) : evC SU2.N (Tp S W) (cat [x, y]) = evC SU2.N W (cat [y, x]) :=
  pk_val S [x, y] 1 0 W (bk_cons hx (bk_cons hy (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hy hx

/-- the mean of a kernel and its transpose -/
def Sw (W : MP) : MP := lin hf hf W (Tp S W)

theorem sw_val (W : MP) (x y : Cf) (hx : x.length = S) (hy : y.length = S) :
    evC SU2.N (Sw S W) (cat [x, y]) = ratR.add (ratR.mul hf (evC SU2.N W (cat [x, y]))) (ratR.mul hf (evC SU2.N W (cat [y, x]))) := by
  unfold Sw
  rw [ev_lin, tp_val S W x y hx hy]

theorem sw_sy (W : MP) : Sy S (Sw S W) := fun x y hx hy _ _ => by
  rw [sw_val S W x y hx hy, sw_val S W y x hy hx]
  exact ratR.add_comm _ _

theorem half_le (u v b : Q) (h1 : ratO.le u b) (h2 : ratO.le v b) : ratO.le (ratR.add (ratR.mul hf u) (ratR.mul hf v)) b := by
  refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (LimLe.le_mulr _ _ _ hf_nn h1) (LimLe.le_mulr _ _ _ hf_nn h2)) (R2aAbs.leq ratR ratO _ _ (Eq.trans ?_ (hf_id b)))
  generalize hf = f
  lib_ring

theorem sw_dom (W U : MP) (hU : Sy S U) (h : Dom S W U) : Dom S (Sw S W) U := fun x y hx hy ux uy => by
  have a := h x y hx hy ux uy
  have b := h y x hy hx uy ux
  rw [← hU x y hx hy ux uy] at b
  rw [sw_val S W x y hx hy]
  refine ⟨half_le _ _ _ a.1 b.1, ?_⟩
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (half_le _ _ _ a.2 b.2)
  generalize evC SU2.N W (cat [x, y]) = u
  generalize evC SU2.N W (cat [y, x]) = v
  generalize hf = f
  lib_ring

theorem tp_tr (W K : MP) (hK : Sy S K) : tr S (cmp S (Tp S W) K) = tr S (cmp S W K) := by
  rw [tr_cyc S W K, tr_two, tr_two]
  refine int_eq (S + S) _ _ (fun c hc uc => ?_)
  obtain ⟨z, x, e, hz, hx, uz, ux⟩ := split S S c hc uc
  have p : evC SU2.N (pk S 2 1 0 (Tp S W)) (cat [z, x]) = evC SU2.N W (cat [z, x]) :=
    (tp_val S (Tp S W) z x hz hx).trans (tp_val S W x z hx hz)
  have q : evC SU2.N (pk S 2 1 0 K) (cat [z, x]) = evC SU2.N K (cat [z, x]) := (tp_val S K z x hz hx).trans (hK x z hx hz ux uz)
  rw [e, OpPow.evm, OpPow.evm, OpPow.ecat z x, p, q]
  exact ratR.mul_comm _ _

/-- **the trace of the symmetrised kernel** -/
theorem sw_tr (W K : MP) (hK : Sy S K) : tr S (cmp S (Sw S W) K) = tr S (cmp S W K) := by
  have l : VE S (cmp S (Sw S W) K) (lin hf hf (cmp S W K) (cmp S (Tp S W) K)) := fun x y hx hy _ _ => by
    rw [ev_lin]
    show evC SU2.N (iL S _) _ = ratR.add (ratR.mul hf (evC SU2.N (iL S _) _)) (ratR.mul hf (evC SU2.N (iL S _) _))
    rw [iL_fz, iL_fz, iL_fz, ← int_l]
    refine int_eq S _ _ (fun z hz _ => ?_)
    rw [ev_lin, fz_val S _ z _ hz, fz_val S _ z _ hz, fz_val S _ z _ hz, cmp_in S _ _ z x y hz hx hy, cmp_in S _ _ z x y hz hx hy, cmp_in S _ _ z x y hz hx hy,
      sw_val S W x z hx hz, tp_val S W x z hx hz]
    generalize evC SU2.N W (cat [x, z]) = u
    generalize evC SU2.N W (cat [z, x]) = v
    generalize evC SU2.N K (cat [z, y]) = w
    generalize hf = f
    lib_ring
  rw [tr_ext S _ _ l, tr_lin, tp_tr S W K hK]
  refine Eq.trans ?_ (hf_id _)
  generalize hf = f
  generalize tr S (cmp S W K) = u
  lib_ring

/-! ## blocks of steps -/

/-- the index of n + 1 blocks of m + 1 steps -/
def kx (m : Nat) : Nat → Nat
  | 0 => m
  | n + 1 => m + kx m n + 1

/-- it is one less than the number of steps -/
theorem kx_steps (m : Nat) : ∀ n, kx m n + 1 = (n + 1) * (m + 1)
  | 0 => (Nat.one_mul (m + 1)).symm
  | n + 1 => by
    show m + kx m n + 1 + 1 = (n + 1 + 1) * (m + 1)
    rw [Nat.succ_mul (n + 1) (m + 1), ← kx_steps m n]
    lib_nat

theorem kp_kp (V : MP) (m : Nat) : ∀ n, VE S (kp S (kp S V m) n) (kp S V (kx m n))
  | 0 => ve_refl S _
  | n + 1 => ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_refl S (kp S V m)) (kp_kp V m n))
      (fun x y hx hy ux uy => (kp_add S V (kx m n) m x y hx hy ux uy).symm)

variable (V W : MP) (m : Nat)

/-- the trace in n + 1 blocks -/
def Zb (n : Nat) : Q := tr S (kp S V (kx m n))

/-- the insertion of W, on one block, with n + 1 further blocks -/
def Nb (n : Nat) : Q := tr S (cmp S W (kp S V (kx m n)))

theorem zb_eq (n : Nat) : tr S (kp S (kp S V m) n) = Zb S V m n := tr_ext S _ _ (kp_kp S V m n)

theorem nb_eq (hV : Sy S V) (n : Nat) : tr S (cmp S (Sw S W) (kp S (kp S V m) n)) = Nb S V W m n :=
  (sw_tr S W _ (kp_sym S (kp S V m) (kp_sym S V hV m) n)).trans (tr_ext S _ _ (cmp_ext S _ _ _ _ (ve_refl S W) (kp_kp S V m n)))

variable (hV : Sy S V) (h : Dom S W (kp S V m))
include hV h

/-- **the change of the mean of an observable on m + 1 time steps under the doubling of the time** -/
theorem loc_bd (j : Nat) (b : Nat) (hb : b = Mj j + Mj j + 1) :
    ratO.le (TimeDecay.pw (ratR.add (ratR.mul (Nb S V W m (b + b)) (Zb S V m (b + b + 1))) (ratR.neg (Nb S V W m (b + b + 1 + (b + b + 1))))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (Zb S V m b) (Zb S V m b)) (ratR.mul (Zb S V m (b + b + 1)) (ratR.mul (Zb S V m (b + b + 1)) (Zb S V m (b + b + 1)))))
        (ratR.mul (pwR ratR (ratR.add (ratR.mul (Zb S V m (b + b + 1)) (Zb S V m (b + b + 1))) (ratR.neg (Zb S V m (b + b + 1 + (b + b + 1) + 1)))) (Mj j))
          (pwR ratR (ratR.add (ratR.mul (Zb S V m (b + b + 1)) (Zb S V m (b + b + 1))) (ratR.neg (Zb S V m (b + b + 1 + (b + b + 1) + 1)))) (Mj j)))) := by
  have hU := kp_sym S V hV m
  have q := InsPow.ins_bd2 S (kp S V m) (Sw S W) hU (sw_sy S W) (sw_dom S W _ hU h) j b hb
  unfold Gk at q
  rw [nb_eq S V W m hV, nb_eq S V W m hV, zb_eq S V m, zb_eq S V m, zb_eq S V m] at q
  exact q

end

end LocIns

#print axioms LocIns.sw_sy
#print axioms LocIns.sw_dom
#print axioms LocIns.sw_tr
#print axioms LocIns.kx_steps
#print axioms LocIns.kp_kp
#print axioms LocIns.loc_bd
