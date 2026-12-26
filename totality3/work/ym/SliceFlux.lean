/-
  ym/SliceFlux — T45, CL1-b3, step 4b, route 3: the even and the odd flux sector of a transfer kernel.
  V is the kernel of one time step and U the same kernel with the centre flux inserted, with U∘U = V∘V and U∘V = V∘U.
    iL_lin, cmp_l, cmp_r   integrals and compositions are linear
    pow_sec                (V + sU)^(n+2) = 2^(n+1) (V^(n+2) + s U V^(n+1)), s = ±1
    sec_nn                 **Z_(2n) + s Z^c_(2n) ≥ 0**
    sec_conv               **(Z_(n+m) + s Z^c_(n+m))² ≤ (Z_(2n) + s Z^c_(2n)) (Z_(2m) + s Z^c_(2m))** for n, m ≥ 1 time steps
  Z_n = tr V^n and Z^c_n = tr(U V^(n−1)) are the traces without and with the flux; no constant depends on the volume.  That the lattice
  kernels satisfy the two relations is not shown here.  Lean 4 core only, no axioms.
-/
import ym.SliceKer

namespace SliceFlux

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer
open IntCS (lin ev_lin)

/-! ## linearity -/

theorem iL_lin (n : Nat) (d c : Q) (F H : MP) (z : Cf) : evC SU2.N (iL n (lin d c F H)) z = ratR.add (ratR.mul d (evC SU2.N (iL n F) z)) (ratR.mul c (evC SU2.N (iL n H) z)) := by
  rw [iL_fz, iL_fz, iL_fz, int_eq n (fz n z (lin d c F H)) (lin d c (fz n z F) (fz n z H)) (fun w hw _ => by
    rw [fz_val n z w _ hw, ev_lin, ev_lin, fz_val n z w _ hw, fz_val n z w _ hw])]
  unfold lin
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale]
  rfl

theorem cmp_l (S : Nat) (d c : Q) (A A' B : MP) : VE S (cmp S (lin d c A A') B) (lin d c (cmp S A B) (cmp S A' B)) := fun x y hx hy ux uy => by
  rw [ev_lin]
  refine Eq.trans ?_ (iL_lin S d c _ _ _)
  refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
  rw [ev_lin, cmp_in S (lin d c A A') B z x y hz hx hy, cmp_in S A B z x y hz hx hy, cmp_in S A' B z x y hz hx hy, ev_lin]
  generalize evC SU2.N B (cat [z, y]) = b
  generalize evC SU2.N A (cat [x, z]) = a
  generalize evC SU2.N A' (cat [x, z]) = a'
  lib_ring

theorem cmp_r (S : Nat) (d c : Q) (A B B' : MP) : VE S (cmp S A (lin d c B B')) (lin d c (cmp S A B) (cmp S A B')) := fun x y hx hy ux uy => by
  rw [ev_lin]
  refine Eq.trans ?_ (iL_lin S d c _ _ _)
  refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
  rw [ev_lin, cmp_in S A (lin d c B B') z x y hz hx hy, cmp_in S A B z x y hz hx hy, cmp_in S A B' z x y hz hx hy, ev_lin]
  generalize evC SU2.N A (cat [x, z]) = a
  generalize evC SU2.N B (cat [z, y]) = b
  generalize evC SU2.N B' (cat [z, y]) = b'
  lib_ring

theorem tr_lin (S : Nat) (d c : Q) (A B : MP) : tr S (lin d c A B) = ratR.add (ratR.mul d (tr S A)) (ratR.mul c (tr S B)) := by
  unfold tr
  rw [int_eq S (pk S 1 0 0 (lin d c A B)) (lin d c (pk S 1 0 0 A) (pk S 1 0 0 B)) (fun x hx _ => by
    rw [ev_lin, pk1 S _ x hx, pk1 S _ x hx, pk1 S _ x hx, ev_lin])]
  unfold lin
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale]
  rfl

/-! ## powers of two -/

def p2 : Nat → Q
  | 0 => ratR.add ratR.one ratR.one
  | n + 1 => ratR.mul (ratR.add ratR.one ratR.one) (p2 n)

theorem two_pos : YMChain.Pos ratR ratO (ratR.add ratR.one ratR.one) := by
  have h := ActLog.cN_pos 2 (Nat.succ_pos 1)
  rw [show SU2Char.cN ratR 2 = ratR.add ratR.one ratR.one by
    show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = _
    lib_ring] at h
  exact h

theorem p2_pos : ∀ n, YMChain.Pos ratR ratO (p2 n)
  | 0 => two_pos
  | n + 1 => HomPos.pos_mul _ _ two_pos (p2_pos n)

theorem p2_mul (a : Nat) : ∀ b, ratR.mul (p2 a) (p2 b) = p2 (a + b + 1)
  | 0 => ratR.mul_comm _ _
  | b + 1 => by
    show ratR.mul (p2 a) (ratR.mul (ratR.add ratR.one ratR.one) (p2 b)) = ratR.mul (ratR.add ratR.one ratR.one) (p2 (a + b + 1))
    rw [← p2_mul a b]
    lib_ring

/-! ## the sectors -/

section
variable (S : Nat) (V U : MP) (s : Q)

/-- the traces with s times the flux -/
def Zs (n : Nat) : Q := ratR.add (tr S (kp S V (n + 1))) (ratR.mul s (tr S (cmp S U (kp S V n))))

/-- the rule for one more factor V + sU -/
theorem step (hs : ratR.mul s s = ratR.one) (K VK : MP) (p : Q)
    (h1 : VE S (cmp S V (cmp S U K)) (cmp S U VK)) (h2 : VE S (cmp S U (cmp S U K)) (cmp S V VK)) :
    VE S (cmp S (lin ratR.one s V U) (lin p (ratR.mul p s) VK (cmp S U K)))
      (lin (ratR.mul (ratR.add ratR.one ratR.one) p) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) p) s) (cmp S V VK) (cmp S U VK)) := fun x y hx hy ux uy => by
  rw [cmp_l S ratR.one s V U _ x y hx hy ux uy, ev_lin, cmp_r S p (ratR.mul p s) V _ _ x y hx hy ux uy, cmp_r S p (ratR.mul p s) U _ _ x y hx hy ux uy, ev_lin, ev_lin, ev_lin,
    h1 x y hx hy ux uy, h2 x y hx hy ux uy]
  generalize evC SU2.N (cmp S V VK) (cat [x, y]) = a
  generalize evC SU2.N (cmp S U VK) (cat [x, y]) = b
  refine Eq.trans (b := ratR.add (ratR.mul p (ratR.add a (ratR.mul (ratR.mul s s) a))) (ratR.mul (ratR.mul p s) (ratR.add b b))) (by lib_ring) ?_
  rw [hs]
  lib_ring

/-- **the powers of V + sU** -/
theorem pow_sec (hs : ratR.mul s s = ratR.one) (hUU : VE S (cmp S U U) (cmp S V V)) (hUV : VE S (cmp S U V) (cmp S V U)) :
    ∀ n, VE S (kp S (lin ratR.one s V U) (n + 1)) (lin (p2 n) (ratR.mul (p2 n) s) (kp S V (n + 1)) (cmp S U (kp S V n)))
  | 0 => fun x y hx hy ux uy => by
    show evC SU2.N (cmp S (lin ratR.one s V U) (lin ratR.one s V U)) (cat [x, y]) = _
    rw [cmp_l S ratR.one s V U _ x y hx hy ux uy, ev_lin, cmp_r S ratR.one s V V U x y hx hy ux uy, cmp_r S ratR.one s U V U x y hx hy ux uy, ev_lin, ev_lin, ev_lin,
      hUU x y hx hy ux uy, ← hUV x y hx hy ux uy]
    show _ = ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (evC SU2.N (cmp S V V) (cat [x, y]))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) s) (evC SU2.N (cmp S U V) (cat [x, y])))
    generalize evC SU2.N (cmp S V V) (cat [x, y]) = a
    generalize evC SU2.N (cmp S U V) (cat [x, y]) = b
    refine Eq.trans (b := ratR.add (ratR.add a (ratR.mul (ratR.mul s s) a)) (ratR.mul s (ratR.add b b))) (by lib_ring) ?_
    rw [hs]
    lib_ring
  | n + 1 => fun x y hx hy ux uy => by
    refine (cmp_ext S _ _ _ _ (ve_refl S _) (pow_sec hs hUU hUV n) x y hx hy ux uy).trans ?_
    refine step S V U s hs (kp S V n) (kp S V (n + 1)) (p2 n) (fun a b ha hb ua ub => ?_) (fun a b ha hb ua ub => ?_) x y hx hy ux uy
    · refine (assoc S V U (kp S V n) a b ha hb ua ub).symm.trans ?_
      refine (cmp_ext S _ _ _ _ hUV (ve_refl S _) a b ha hb ua ub).symm.trans ?_
      exact assoc S U V (kp S V n) a b ha hb ua ub
    · refine (assoc S U U (kp S V n) a b ha hb ua ub).symm.trans ?_
      refine (cmp_ext S _ _ _ _ hUU (ve_refl S _) a b ha hb ua ub).trans ?_
      exact assoc S V V (kp S V n) a b ha hb ua ub

theorem tr_sec (hs : ratR.mul s s = ratR.one) (hUU : VE S (cmp S U U) (cmp S V V)) (hUV : VE S (cmp S U V) (cmp S V U)) (n : Nat) :
    tr S (kp S (lin ratR.one s V U) (n + 1)) = ratR.mul (p2 n) (Zs S V U s n) := by
  rw [tr_ext S _ _ (pow_sec S V U s hs hUU hUV n), tr_lin]
  unfold Zs
  lib_ring

theorem sy_sec (hV : Sy S V) (hU : Sy S U) : Sy S (lin ratR.one s V U) := fun x y hx hy ux uy => by
  rw [ev_lin, ev_lin, hV x y hx hy ux uy, hU x y hx hy ux uy]

/-- **both sectors are nonnegative at even times** -/
theorem sec_nn (hs : ratR.mul s s = ratR.one) (hV : Sy S V) (hU : Sy S U) (hUU : VE S (cmp S U U) (cmp S V V)) (hUV : VE S (cmp S U V) (cmp S V U)) (n : Nat) :
    ratO.le ratR.zero (Zs S V U s (n + n)) := by
  have k := kp_sym S _ (sy_sec S V U s hV hU) n
  have a := IntCS.int_sq (S + S) (kp S (lin ratR.one s V U) n)
  rw [← tr_cmp S _ _ k, ← tr_ext S _ _ (kp_add S (lin ratR.one s V U) n n), tr_sec S V U s hs hUU hUV (n + n)] at a
  exact B2Box.nn_cancel ratR ratO _ _ (p2_pos (n + n)) a

/-- **log-convexity in each sector**, with no constant -/
theorem sec_conv (hs : ratR.mul s s = ratR.one) (hV : Sy S V) (hU : Sy S U) (hUU : VE S (cmp S U U) (cmp S V V)) (hUV : VE S (cmp S U V) (cmp S V U)) (n m : Nat) :
    ratO.le (ratR.mul (Zs S V U s (n + m)) (Zs S V U s (n + m))) (ratR.mul (Zs S V U s (n + n)) (Zs S V U s (m + m))) := by
  have a := UVRec.to_sub ratR ratO _ _ (log_conv S _ (sy_sec S V U s hV hU) n m)
  rw [tr_sec S V U s hs hUU hUV (n + m), tr_sec S V U s hs hUU hUV (n + n), tr_sec S V U s hs hUU hUV (m + m)] at a
  have e1 := p2_mul (n + m) (n + m)
  have e2 := p2_mul (n + n) (m + m)
  rw [show n + n + (m + m) + 1 = n + m + (n + m) + 1 by lib_nat, ← e1] at e2
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ (HomPos.pos_mul _ _ (p2_pos (n + m)) (p2_pos (n + m))) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  generalize Zs S V U s (n + m) = x
  generalize Zs S V U s (n + n) = y
  generalize Zs S V U s (m + m) = z
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (p2 (n + n)) (p2 (m + m))) (ratR.mul y z)) (ratR.neg (ratR.mul (ratR.mul (p2 (n + m)) (p2 (n + m))) (ratR.mul x x)))) (by
    generalize p2 (n + n) = a1
    generalize p2 (m + m) = a2
    generalize p2 (n + m) = a3
    lib_ring) ?_
  rw [e2]
  generalize ratR.mul (p2 (n + m)) (p2 (n + m)) = q
  lib_ring

end

end SliceFlux

#print axioms SliceFlux.pow_sec
#print axioms SliceFlux.sec_nn
#print axioms SliceFlux.sec_conv
