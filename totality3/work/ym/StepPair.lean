/-
  ym/StepPair — T45, CL1-b3 step 4b and CL3, route (1), step 15: a one-step insertion as a symmetric insertion in two steps.
  V is the symmetric step kernel and W a symmetric kernel with |W| ≤ V pointwise (the step with a time plaquette inserted, ym/StepIns).
    tr_cyc    tr (A∘B) = tr (B∘A) for any two kernels
    Sm        the mean of W∘V and V∘W: symmetric (sm_sy), at most V∘V in absolute value (sm_dom)
    sm_tr     **its trace against the powers of V is that of W with one more step**
    ins_pow   **with I_n = tr (W K_(n−1)) the insertion in n steps and z_n = tr K_n,
              (I_(2a+4) z_(2b+2) − I_(2a+2b+6))^(2^j) ≤ (z_(2a+2) z_(2b+2) − z_(2a+2b+4))^(2^j) tr (V∘V)^(2^j), j ≥ 1**
  so the numbers of steps are even on both sides and the time side of the box may be a power of two.
  Kernel level, at a fixed truncation, with no constant depending on the slice.  Lean 4 core only, no axioms.
-/
import ym.WedgeForm

namespace StepPair

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab)
open GramCorr (int_l)
open WedgeLoss (hf hf_id)
open OpPow (evm Dom dom_cmp sqk)
open WedgeForm (rot rot_val rtp kp_pow)

section
variable (S : Nat)

/-- the trace of a composition as one integral -/
theorem tr_two (A B : MP) : tr S (cmp S A B) = integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 0 A) B) := by
  rw [int_iL S S]
  refine int_eq S _ _ (fun x hx _ => ?_)
  rw [pk1 S _ x hx]
  refine iL_ext S _ _ _ _ (fun z hz _ => ?_)
  have p : evC SU2.N (pk S 2 1 0 A) (cat [z, x]) = evC SU2.N A (cat [x, z]) := pk_val S [z, x] 1 0 A (bk_cons hz (bk_cons hx (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hx hz
  rw [cmp_in S A B z x x hz hx hx, OpPow.ecat z x, evm, p]

/-- **the trace is cyclic** -/
theorem tr_cyc (A B : MP) : tr S (cmp S A B) = tr S (cmp S B A) := by
  rw [tr_two, tr_two, rot S S, ← int_iL S S]
  refine int_eq (S + S) _ _ (fun c hc uc => ?_)
  obtain ⟨x, z, e, hx, hz, _, _⟩ := split S S c hc uc
  have p : evC SU2.N (pk S 2 1 0 A) (cat [z, x]) = evC SU2.N A (cat [x, z]) := pk_val S [z, x] 1 0 A (bk_cons hz (bk_cons hx (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hx hz
  have q : evC SU2.N (pk S 2 1 0 B) (cat [x, z]) = evC SU2.N B (cat [z, x]) := pk_val S [x, z] 1 0 B (bk_cons hx (bk_cons hz (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hz hx
  rw [e, rot_val S S _ z x hz hx, evm, evm, OpPow.ecat z x, OpPow.ecat x z, p, q]
  exact ratR.mul_comm _ _

variable (V W : MP)

/-- the mean of W∘V and V∘W -/
def Sm : MP := lin hf hf (cmp S W V) (cmp S V W)

theorem sm_val (c : Cf) : evC SU2.N (Sm S V W) c = ratR.add (ratR.mul hf (evC SU2.N (cmp S W V) c)) (ratR.mul hf (evC SU2.N (cmp S V W) c)) := ev_lin _ _ _ _ _

theorem sm_sy (hV : Sy S V) (hW : Sy S W) : Sy S (Sm S V W) := fun x y hx hy ux uy => by
  rw [sm_val, sm_val, cmp_tr S W V hW hV x y hx hy ux uy, cmp_tr S V W hV hW x y hx hy ux uy]
  exact ratR.add_comm _ _

theorem half_nn (f : Q) (h : ∀ t : Q, ratR.mul (ratR.add f f) t = t) : ratO.le ratR.zero f := by
  have q := SphPos.sq0 f
  exact ratO.le_trans _ _ _ (LimLe.add_nn _ _ q q) (R2aAbs.leq ratR ratO _ _ (Eq.trans (by lib_ring) (h f)))

theorem hf_nn : ratO.le ratR.zero hf := half_nn hf hf_id

theorem ab_nn (x b : Q) (h : ab ratR ratO x b) : ratO.le ratR.zero b := by
  have q := ratO.mul_nonneg _ _ hf_nn (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ h.1) (UVRec.to_sub ratR ratO _ _ h.2))
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ((?_ : _ = ratR.mul (ratR.add hf hf) b).trans (hf_id b)))
  generalize hf = f
  lib_ring

theorem dom_self (h : Dom S W V) : Dom S V V := fun x y hx hy ux uy => GramCorr.self _ (ab_nn _ _ (h x y hx hy ux uy))

theorem sm_dom (h : Dom S W V) : Dom S (Sm S V W) (cmp S V V) := fun x y hx hy ux uy => by
  have a := dom_cmp S W V V V h (dom_self S V W h) x y hx hy ux uy
  have b := dom_cmp S V V W V (dom_self S V W h) h x y hx hy ux uy
  rw [sm_val]
  have m : ∀ u v b : Q, ratO.le u b → ratO.le v b → ratO.le (ratR.add (ratR.mul hf u) (ratR.mul hf v)) b := fun u v b h1 h2 => by
    refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (LimLe.le_mulr _ _ _ hf_nn h1) (LimLe.le_mulr _ _ _ hf_nn h2)) (R2aAbs.leq ratR ratO _ _ (Eq.trans ?_ (hf_id b)))
    generalize hf = f
    lib_ring
  refine ⟨m _ _ _ a.1 b.1, ?_⟩
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (m _ _ _ a.2 b.2)
  generalize evC SU2.N (cmp S W V) (cat [x, y]) = u
  generalize evC SU2.N (cmp S V W) (cat [x, y]) = v
  generalize hf = f
  lib_ring

theorem tr_lin (d c : Q) (A B : MP) : tr S (lin d c A B) = ratR.add (ratR.mul d (tr S A)) (ratR.mul c (tr S B)) := by
  refine (int_eq S _ (lin d c (pk S 1 0 0 A) (pk S 1 0 0 B)) (fun x hx _ => ?_)).trans (int_l S d c _ _)
  rw [pk1 S _ x hx, ev_lin, ev_lin, pk1 S A x hx, pk1 S B x hx]

/-- **the trace against the powers of the step kernel** -/
theorem sm_tr (n : Nat) : tr S (cmp S (Sm S V W) (kp S V n)) = tr S (cmp S W (kp S V (n + 1))) := by
  have e1 : tr S (cmp S (cmp S W V) (kp S V n)) = tr S (cmp S W (kp S V (n + 1))) := tr_ext S _ _ (assoc S W V (kp S V n))
  have e2 : tr S (cmp S (cmp S V W) (kp S V n)) = tr S (cmp S W (kp S V (n + 1))) :=
    (tr_ext S _ _ (assoc S V W (kp S V n))).trans ((tr_cyc S V (cmp S W (kp S V n))).trans ((tr_ext S _ _ (assoc S W (kp S V n) V)).trans
      (tr_ext S _ _ (cmp_ext S _ _ _ _ (ve_refl S W) (fun x y hx hy ux uy => (kp_add S V 0 n x y hx hy ux uy).symm)))))
  have l : VE S (cmp S (Sm S V W) (kp S V n)) (lin hf hf (cmp S (cmp S W V) (kp S V n)) (cmp S (cmp S V W) (kp S V n))) := fun x y hx hy _ _ => by
    rw [ev_lin]
    show evC SU2.N (iL S _) _ = ratR.add (ratR.mul hf (evC SU2.N (iL S _) _)) (ratR.mul hf (evC SU2.N (iL S _) _))
    rw [iL_fz, iL_fz, iL_fz, ← int_l]
    refine int_eq S _ _ (fun z hz _ => ?_)
    rw [ev_lin, fz_val S _ z _ hz, fz_val S _ z _ hz, fz_val S _ z _ hz, cmp_in S _ _ z x y hz hx hy, cmp_in S _ _ z x y hz hx hy, cmp_in S _ _ z x y hz hx hy, sm_val]
    generalize evC SU2.N (cmp S W V) (cat [x, z]) = u
    generalize evC SU2.N (cmp S V W) (cat [x, z]) = v
    generalize evC SU2.N (kp S V n) (cat [z, y]) = w
    generalize hf = f
    lib_ring
  rw [tr_ext S _ _ l, tr_lin, e1, e2]
  refine Eq.trans ?_ (hf_id _)
  generalize hf = f
  generalize tr S (cmp S W (kp S V (n + 1))) = u
  lib_ring

/-- **the change of a one-step insertion against the traces** -/
theorem ins_pow (hV : Sy S V) (hW : Sy S W) (h : Dom S W V) (a b j : Nat) :
    ratO.le (TimeDecay.pw (ratR.add (ratR.mul (tr S (cmp S W (kp S V (a + a + 1 + 1)))) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (cmp S W (kp S V (a + b + 1 + (b + a + 1) + 1 + 1)))))) (j + 1))
      (ratR.mul (TimeDecay.pw (ratR.add (ratR.mul (tr S (kp S V (a + a + 1))) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (kp S V (a + b + 1 + (b + a + 1) + 1))))) (j + 1)) (tr S (sqk S (cmp S V V) (j + 1)))) := by
  have q := kp_pow S V hV (Sm S V W) (cmp S V V) (sm_sy S V W hV hW) (sm_dom S V W h) a b j
  rw [sm_tr, sm_tr] at q
  exact q

end

end StepPair

#print axioms StepPair.tr_cyc
#print axioms StepPair.sm_sy
#print axioms StepPair.sm_dom
#print axioms StepPair.sm_tr
#print axioms StepPair.ins_pow
