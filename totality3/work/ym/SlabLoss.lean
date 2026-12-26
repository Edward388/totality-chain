/-
  ym/SlabLoss — T45, CL1-b3 (Band0, step 2): the loss of a box grows at most like a power of β to the volume of a time slice.
    e_pow      e_N(n) ≤ D^n when e_N(1) ≤ D
    slab       the slabs with time sides 2 and 4 over a base of V sites: Z(2)² ≤ (K_n)^V Z(4) for β ≤ n
    Kn         K_n = D^576 (2n + 47)^32, a polynomial in n which does not depend on the box
    loss_slab  the same bound for the time sides 2^(i+1) and 2^(i+2), because the loss does not grow with the time side
    loss_area  **Ls g k (K_n^(a^3)), a = 2^(k+2), for all k and all β ≤ n**
  ym/BandZero had a constant of the size exp(β · volume) for the box k; here the logarithm of the loss is at most a constant times
  a^3 log(β + 2).  The bound still grows with the box, so Band0 stays open.  Only the peaked weight and reflection positivity are used.
  Lean 4 core only, no axioms.
-/
import ym.BoxPeak
import ym.MeanLim

namespace SlabLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq GBox
open TwistBox (St sg pls rg)
open RadMom (ab ab_nn ab_le)
open LinkIntegral (pwR)
open SU2Char (cN)
open PlaqW LinkW LinkWSU2
open WilPart (loss loss_le loss_mul)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedStep (F0 cm sq le_cg sd sd_big)
open ExpProdE (expR sumR prodR PE PosC evR)
open ExpRat (cfQ)
open StartSmall (KK kk_nn ba_kk)
open BoxDbl (b2 b2_nn An)
open SideLim (dd Loss loss_next)
open LossFall (Ls fq)
open LossSplit (hq)
open RpLim (TT err_small)
open TwoUp (ee sp ev_nn)
open WedgeConv (Mj)

/-! ## the truncated exponential -/

theorem ev_pos (x : Nat → Q) (hx : ∀ i, ratO.le ratR.zero (x i)) : ∀ e : PE Q, PosC ratR ratO e → ratO.le ratR.zero (evR ratR x e)
  | .c _, h => h
  | .v i, _ => hx i
  | .add e f, h => LimLe.add_nn _ _ (ev_pos x hx e h.1) (ev_pos x hx f h.2)
  | .mul e f, h => ratO.mul_nonneg _ _ (ev_pos x hx e h.1) (ev_pos x hx f h.2)

/-- e_N(Σ x_p) ≤ Π e_N(x_p) -/
theorem sum_prod (x : Nat → Q) (hx : ∀ i, ratO.le ratR.zero (x i)) (N P : Nat) : ratO.le (expR ratR cfQ N (sumR ratR x P)) (prodR ratR cfQ N x P) := by
  have e := ExpProdE.dE_eq ratR cfQ rfl ExpRat.lawQ x N P
  have p := ev_pos x hx _ (ExpProdE.dE_pos ratR ratO cfQ one_nn ExpRat.cfQ_nn N P)
  rw [← e]
  refine UVRec.of_cert ratR ratO _ _ _ p ?_
  generalize expR ratR cfQ N (sumR ratR x P) = y
  generalize evR ratR x (ExpProdE.dE ratR cfQ N P) = z
  lib_ring

theorem ones : ∀ n, sumR ratR (fun _ => ratR.one) n = cN ratR n
  | 0 => rfl
  | n + 1 => by
    show ratR.add (sumR ratR (fun _ => ratR.one) n) ratR.one = ratR.add ratR.one (cN ratR n)
    rw [ones n]
    generalize cN ratR n = x
    lib_ring

/-- **e_N(n) ≤ D^n** -/
theorem e_pow (D : Q) (N : Nat) (hD : ratO.le (expR ratR cfQ N ratR.one) D) (n : Nat) : ratO.le (expR ratR cfQ N (cN ratR n)) (pwR ratR D n) := by
  have s := sum_prod (fun _ => ratR.one) (fun _ => one_nn) N n
  rw [ones] at s
  have q : ∀ n, prodR ratR cfQ N (fun _ => ratR.one) n = pwR ratR (expR ratR cfQ N ratR.one) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun y => ratR.mul y (expR ratR cfQ N ratR.one)) ih
  rw [q] at s
  exact ratO.le_trans _ _ _ s (TwistGrow.pw_up _ _ (ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N _ one_nn) hD n)

theorem zz (x : Q) : ratR.add x (ratR.add ratR.zero ratR.zero) = x := by lib_ring

/-- the error of the exponential law tends to 0 -/
theorem tt_ev (b : Q) (hb : ratO.le ratR.zero b) : Le (fun m => TT b (od m)) (fun _ => ratR.zero) := fun δ hδ => by
  obtain ⟨N0, h⟩ := err_small b δ (BoxConv.nn0 hb) (BoxConv.nn0 hδ.1) hδ.2
  refine ⟨N0, fun i => ?_⟩
  have t : ratO.le (TT b (od (N0 + i))) δ := by
    apply VThetaLo.le_of_sub_nn ratR ratO
    rw [show od (N0 + i) = N0 + (N0 + 2 * i + 2) from (show 2 * (N0 + i) + 2 = N0 + (N0 + 2 * i + 2) by lib_nat)]
    exact BoxConv.le0 (h _)
  show ratO.le _ (ratR.add ratR.zero δ)
  exact ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ (by lib_ring))

/-! ## counting -/

theorem rg_len : ∀ n, (rg n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (rg_len n)

theorem ss_c {A : Type} (c : Q) : ∀ l : List A, ss (fun _ => c) l = ratR.mul (cN ratR l.length) c
  | [] => by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring
  | _ :: l => by
    show ratR.add c (ss (fun _ => c) l) = ratR.mul (ratR.add ratR.one (cN ratR l.length)) c
    rw [ss_c c l]
    lib_ring

/-- the number of plaquettes is six times the number of sites -/
theorem kk_cnt (s : St) : KK s = cN ratR (s.1 * (s.2.1 * (s.2.2.1 * (s.2.2.2 * 6)))) := by
  unfold KK
  rw [ss_st, BoxPeak.ss_len pls]
  rw [ss_ext _ (fun _ => ratR.mul (cN ratR s.2.1) (ratR.mul (cN ratR s.2.2.1) (ratR.mul (cN ratR s.2.2.2) (cN ratR 6)))) _ (fun a _ => by
    rw [ss_ext _ (fun _ => ratR.mul (cN ratR s.2.2.1) (ratR.mul (cN ratR s.2.2.2) (cN ratR 6))) _ (fun b _ => by
      rw [ss_ext _ (fun _ => ratR.mul (cN ratR s.2.2.2) (cN ratR 6)) _ (fun c _ => (ss_c _ _).trans (by rw [rg_len]; rfl))]
      exact (ss_c _ _).trans (by rw [rg_len]))]
    exact (ss_c _ _).trans (by rw [rg_len]))]
  rw [ss_c, rg_len, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]

/-- the slab with the time side t over L -/
abbrev sb (L : Tr) (t : Nat) : St := (L.1, L.2.1, L.2.2, t)

/-- the number of sites of the base -/
abbrev vl (L : Tr) : Nat := L.1 * L.2.1 * L.2.2

theorem kk2 (L : Tr) : KK (sb L 2) = cN ratR (12 * vl L) := by
  rw [kk_cnt]
  exact congrArg (cN ratR) (show L.1 * (L.2.1 * (L.2.2 * (2 * 6))) = 12 * (L.1 * L.2.1 * L.2.2) by lib_nat)

theorem kk4 (L : Tr) : KK (sb L 4) = ratR.add (KK (sb L 2)) (KK (sb L 2)) := by
  rw [kk_cnt, kk_cnt, ← SU2Char.cN_add]
  exact congrArg (cN ratR) (show L.1 * (L.2.1 * (L.2.2 * (4 * 6))) = L.1 * (L.2.1 * (L.2.2 * (2 * 6))) + L.1 * (L.2.1 * (L.2.2 * (2 * 6))) by lib_nat)

theorem ng4 (L : Tr) : nG (sb L 4) = 16 * vl L := show L.1 * L.2.1 * L.2.2 * 4 * 4 = 16 * (L.1 * L.2.1 * L.2.2) by lib_nat

/-! ## the slabs -/

/-- (2n + 47)² -/
def qn (n : Nat) : Q := qN ((2 * (n + 23) + 1) * (2 * (n + 23) + 1))

theorem qn_nn (n : Nat) : ratO.le ratR.zero (qn n) := by
  unfold qn
  rw [← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn _

/-- **the constant, a polynomial in n** -/
def Kn (D : Q) (n : Nat) : Q := ratR.mul (pwR ratR D 576) (pwR ratR (qn n) 16)

theorem loss_nn (j : Nat) : ratO.le ratR.zero (loss j) := by
  apply B2Box.nn_cancel ratR ratO (qN (4 * j + 98)) _ (by
    rw [← HaarPos.cN_q]
    exact SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne _ (Nat.succ_le_succ (Nat.zero_le _)))
  rw [loss_mul, ← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn _

/-- n l_n ≤ 24 -/
theorem n_loss (n : Nat) : ratO.le (ratR.mul (cN ratR n) (loss n)) (cN ratR 24) := by
  have a := loss_mul n
  rw [← HaarPos.cN_q, ← HaarPos.cN_q, show 4 * n + 98 = 4 * n + 98 from rfl, SU2Char.cN_add, SU2CharExp.cN_mul, show 96 = 4 * 24 from rfl, SU2CharExp.cN_mul] at a
  have p := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn 98) (loss_nn n)
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO (cN ratR 4) _ (SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne 4 (Nat.succ_le_succ (Nat.zero_le _))) ?_
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (ratR.mul (cN ratR 4) (cN ratR 24)) (ratR.neg (ratR.mul (ratR.mul (cN ratR 4) (cN ratR n)) (loss n)))) ?_ ?_
  · rw [← a]
    generalize cN ratR 4 = f
    generalize cN ratR 98 = h
    generalize cN ratR n = x
    generalize loss n = l
    lib_ring
  · generalize cN ratR 4 = f
    generalize cN ratR 24 = h
    generalize cN ratR n = x
    generalize loss n = l
    lib_ring

theorem pf_ab (s : St) (β : Q) (hβ : ratO.le ratR.zero β) (m : Nat) : ab ratR ratO (PF s F0 β m) (ee (od m) (bA s β)) := by
  show ab ratR ratO (zn s (sg F0) β m) _
  rw [zn_int]
  refine int_ab _ _ _ (fun c hc uc => ?_)
  rw [TrBox.ev_sc, zg_val s _ β (od m) c hc uc, e_norm]
  exact ab_exp (od m) _ _ (act_ab s _ BandZero.s0_ab β hβ _ (fun z μ => UnitAct.lq_un c _ uc))

theorem ab_self' {b : Q} (hb : ratO.le ratR.zero b) : ab ratR ratO b b := TrunProd.ab_self b hb

/-- the arithmetic of one order -/
theorem arith (X Z EB E2 Ex Ey DD q M T1 T2 : Q) (hX0 : ratO.le ratR.zero X) (hX : ratO.le X EB) (h2 : ratO.le (ratR.mul EB EB) (ratR.add E2 T1))
    (h3 : ratO.le E2 (ratR.add (ratR.mul Ex Ey) T2)) (h4 : ratO.le Ex DD) (hD : ratO.le ratR.zero DD) (hy : ratO.le ratR.zero Ey) (h5 : ratO.le (ratR.mul Ey M) Z)
    (hq : ratO.le ratR.zero q) (h6 : ratO.le ratR.one (ratR.mul q M)) : ratO.le (ratR.mul X X) (ratR.add (ratR.mul (ratR.mul DD q) Z) (ratR.add T1 T2)) := by
  have s0 := UVRec.to_sub ratR ratO _ _ hX
  have s1 := ratO.mul_nonneg _ _ s0 (LimLe.add_nn _ _ (ratO.le_trans _ _ _ hX0 hX) hX0)
  have s4 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h4) hy
  have s6 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hD hy) (UVRec.to_sub ratR ratO _ _ h6)
  have s5 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hD hq) (UVRec.to_sub ratR ratO _ _ h5)
  exact UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ s1 (UVRec.to_sub ratR ratO _ _ h2)) (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ h3) s4)) (LimLe.add_nn _ _ s6 s5)) (by lib_ring)

set_option maxHeartbeats 1000000 in
/-- **the two slabs** -/
theorem slab (D : Q) (hD : ∀ N, ratO.le (expR ratR cfQ N ratR.one) D) (D0 : ratO.le ratR.zero D) (L : Tr) (ha : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (β : Q) (hβ : ratO.le ratR.zero β) (n : Nat) (hn : ratO.le β (cN ratR n)) :
    Le (sq (PF (sb L 2) F0 β)) (cm (pwR ratR (Kn D n) (vl L)) (PF (sb L 4) F0 β)) := by
  have B0 : ratO.le ratR.zero (bA (sb L 2) β) := by
    rw [ba_kk]
    exact ratO.mul_nonneg _ _ hβ (kk_nn _)
  have BB0 := LimLe.add_nn _ _ B0 B0
  have e4 : bA (sb L 4) β = ratR.add (bA (sb L 2) β) (bA (sb L 2) β) := by
    rw [ba_kk, ba_kk, kk4]
    generalize KK (sb L 2) = x
    lib_ring
  have l0 := loss_nn n
  have l1 := loss_le n
  -- the exponent that is lost
  have hx : ratO.le (ratR.mul (ratR.add (bA (sb L 2) β) (bA (sb L 2) β)) (loss n)) (cN ratR (576 * (vl L))) := by
    have k0 := kk_nn (sb L 2)
    have u1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hn) l0) (LimLe.add_nn _ _ k0 k0)
    have u2 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (n_loss n)) (LimLe.add_nn _ _ k0 k0)
    have c : cN ratR (576 * (vl L)) = ratR.mul (cN ratR 24) (ratR.add (KK (sb L 2)) (KK (sb L 2))) := by
      rw [kk2, ← SU2Char.cN_add, ← SU2CharExp.cN_mul]
      exact congrArg (cN ratR) (show 576 * (vl L) = 24 * (12 * vl L + 12 * vl L) by lib_nat)
    rw [c, ba_kk]
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ u1 u2) ?_
    generalize KK (sb L 2) = x
    generalize loss n = l
    generalize cN ratR n = y
    generalize cN ratR 24 = z
    lib_ring
  have x0 := ratO.mul_nonneg _ _ BB0 l0
  have ax : ab ratR ratO (ratR.mul (ratR.add (bA (sb L 2) β) (bA (sb L 2) β)) (loss n)) (cN ratR (576 * (vl L))) :=
    ⟨hx, UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (B2Box.cN_nn ratR ratO one_nn (576 * (vl L))) x0) (by lib_ring)⟩
  have sum : ratR.add (ratR.mul (ratR.add (bA (sb L 2) β) (bA (sb L 2) β)) (loss n)) (ratR.mul (ratR.add (bA (sb L 2) β) (bA (sb L 2) β)) (ratR.add ratR.one (ratR.neg (loss n)))) =
      ratR.add (bA (sb L 2) β) (bA (sb L 2) β) := by
    generalize bA (sb L 2) β = x
    generalize loss n = l
    lib_ring
  have b1 := RatUni.ab_frac _ _ BB0 l0 l1
  have b2' := RatUni.ab_frac _ _ BB0 l1 (ratO.le_trans _ _ _ l0 (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
  have q6 : ratO.le ratR.one (ratR.mul (pwR ratR (qn n) (16 * (vl L))) (pwR ratR (haarSU2 (w0p 2 (2 * (n + 23)))) (16 * (vl L)))) := by
    rw [← CSGap.pw_mul]
    exact RatUp.pw_ge _ (w_low (2 * (n + 23))) _
  have dk : ratR.mul (pwR ratR D (576 * (vl L))) (pwR ratR (qn n) (16 * (vl L))) = pwR ratR (Kn D n) (vl L) := by
    unfold Kn
    rw [CSGap.pw_mul, FamLim.pw_mulQ D 576 (vl L), FamLim.pw_mulQ (qn n) 16 (vl L)]
  have main : ∀ m, ratO.le (sq (PF (sb L 2) F0 β) m) (ratR.add (cm (pwR ratR (Kn D n) (vl L)) (PF (sb L 4) F0 β) m)
      (ratR.add (TT (bA (sb L 2) β) (od m)) (TT (ratR.add (bA (sb L 2) β) (bA (sb L 2) β)) (od m)))) := fun m => by
    have z0 := ratO.le_trans _ _ _ one_nn (zn_low (sb L 2) ⟨ha.1, ha.2.1, ha.2.2, Nat.lt_succ_self 1⟩ (sg F0) β m)
    have p := (sp _ _ _ (ab_self' B0) (ab_self' B0) (od m)).1
    have r := (sp _ _ _ b1 b2' (od m)).2
    rw [sum] at r
    have pk := BoxPeak.peak_low (sb L 4) β hβ n m
    rw [e4, ng4] at pk
    have t := arith _ _ _ _ _ _ _ _ _ _ _ z0 (pf_ab (sb L 2) β hβ m).1 p r
      (ratO.le_trans _ _ _ (ab_exp (od m) _ _ ax).1 (e_pow D (od m) (hD _) _)) (TwistGrow.pw_nn _ D0 _) (ev_nn _ m) pk (TwistGrow.pw_nn _ (qn_nn n) _) q6
    rw [dk] at t
    exact t
  have T := le_add _ _ _ _ (le_ref (cm (pwR ratR (Kn D n) (vl L)) (PF (sb L 4) F0 β))) (le_add _ _ _ _ (tt_ev _ B0) (tt_ev _ BB0))
  exact le_tran _ _ _ (le_of _ _ main) (le_cg _ _ _ _ (fun _ => rfl) (fun m => zz _) T)

/-! ## all boxes -/

theorem loss_it (L : Tr) (g C : Q) (hg : ratO.le ratR.zero g) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (h : Loss L g s0 C 0) : ∀ i, Loss L g s0 C (Mj i)
  | 0 => h
  | i + 1 => loss_next L g s0 hg s0_ab hL C (Mj i) (loss_it L g C hg hL h i)

/-- **all time sides 2^(i+1), 2^(i+2) over any base** -/
theorem loss_slab (D : Q) (hD : ∀ N, ratO.le (expR ratR cfQ N ratR.one) D) (D0 : ratO.le ratR.zero D) (L : Tr) (ha : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (hn : ratO.le (b2 g) (cN ratR n)) (i : Nat) :
    Loss L g s0 (pwR ratR (Kn D n) (vl L)) (Mj i) :=
  loss_it L g _ hg ha (le_cg _ _ _ _ (fun m => congrArg (fun y => ratR.mul y y) (pn_0 m L (dd 0) g).symm) (fun m => congrArg (ratR.mul _) (pn_0 m L (dd (dd 0)) g).symm)
    (slab D hD D0 L ha (b2 g) (b2_nn g hg) n hn)) i

/-- **the loss of the box k** -/
theorem loss_area : ∃ D : Q, ratO.le ratR.zero D ∧ ∀ g, ratO.le ratR.zero g → ∀ n, ratO.le (b2 g) (cN ratR n) → ∀ k, Ls g k (pwR ratR (Kn D n) (2 ^ (k + 2) * 2 ^ (k + 2) * 2 ^ (k + 2))) := by
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif ratR.one one_nn
  have D0 := LimLe.add_nn _ _ (ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N1 _ one_nn) (LimLe.add_nn _ _ one_nn one_nn)
  refine ⟨_, D0, fun g hg n hn k => ?_⟩
  have e2 : 2 ^ (k + 2) = sd (Mj k) := (MeanLim.mj_pow k).symm
  have e1 : 2 ^ (k + 1) = dd (Mj k) + 1 := by
    have t : ∀ i, 2 ^ (i + 1) = dd (Mj i) + 1 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        show 2 ^ (i + 1) * 2 = dd (Mj i) + dd (Mj i) + 1 + 1
        rw [ih]
        lib_nat
    exact t k
  have ha : 1 < 2 ^ (k + 2) := by
    rw [e2]
    exact sd_big _
  have l := loss_slab _ h1 D0 (2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2)) ⟨ha, ha, ha⟩ g hg n hn k
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) l
  · have r := (LossSide.rev (2 ^ (k + 1)) (2 ^ (k + 2)) (2 ^ (k + 2)) (2 ^ (k + 2)) (b2 g) m).trans ((congrArg (fun t => PF (2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2), t) F0 (b2 g) m) e1).trans
      (pn_0 m (2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2)) (dd (Mj k)) g).symm)
    exact congrArg (fun y => ratR.mul y y) r.symm
  · have r := (congrArg (fun t => PF (2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2), t) F0 (b2 g) m) e2).trans (pn_0 m (2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2)) (dd (dd (Mj k))) g).symm
    exact congrArg (ratR.mul _) r.symm

end SlabLoss

#print axioms SlabLoss.e_pow
#print axioms SlabLoss.slab
#print axioms SlabLoss.loss_slab
#print axioms SlabLoss.loss_area
