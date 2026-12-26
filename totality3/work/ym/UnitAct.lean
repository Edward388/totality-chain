/-
  ym/UnitAct — T45, CL1-b2, step 4b: the plaquette variables of the box at a configuration of rational unit quaternions, and the
  lower bound of the doubly twisted action there.
    Rep         a complex 2 x 2 matrix is the matrix of a quaternion; products, conjugates and traces
    lq          the quaternion of link b of a configuration
    wv_lq       w_p = the real part of the plaquette quaternion
    act_pt      **Σ_p (1 − s_p w_p) ≥ 2/3 at every unit configuration of the doubly twisted box**
    sum_pt      Σ_p s_p w_p ≤ (number of plaquettes) − 2/3 there (multiplied by three)
  Lean 4 core only, no axioms.
-/
import ym.IntPos
import ym.BoxFlux

namespace UnitAct

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos
open PlaqAlg PlaqCert PlaqW TwistGap SheetSum RectStokes TwistBox RpPlaq BoxFlux

theorem pe {a b c d : Q} (h : a = c) (k : b = d) : (a, b) = (c, d) := by rw [h, k]

theorem sQ2 (f : Nat → Q) : sQ 2 f = ratR.add (f 0) (f 1) := by
  rw [sQ_succ 1, sQ_succ 0]
  show ratR.add (ratR.add ratR.zero (f 0)) (f 1) = _
  lib_ring

/-- A is the matrix of the quaternion q -/
structure Rep (A : CQ) (q : H4 Q) : Prop where
  e00 : A 0 0 = (q.w, q.v.x)
  e01 : A 0 1 = (q.v.y, q.v.z)
  e10 : A 1 0 = (ratR.neg q.v.y, q.v.z)
  e11 : A 1 1 = (q.w, ratR.neg q.v.x)

theorem rep_ext (A B : CQ) (q : H4 Q) (h : ∀ i j, A i j = B i j) (hB : Rep B q) : Rep A q :=
  ⟨(h 0 0).trans hB.e00, (h 0 1).trans hB.e01, (h 1 0).trans hB.e10, (h 1 1).trans hB.e11⟩

theorem rep_mul (A B : CQ) (p q : H4 Q) (hA : Rep A p) (hB : Rep B q) : Rep (qMul 2 A B) (qm ratR p q) := by
  cases p with | mk p0 pv =>
  cases pv with | mk p1 p2 p3 =>
  cases q with | mk q0 qv' =>
  cases qv' with | mk q1 q2 q3 =>
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qMul
    rw [sQ2, sQ2, hA.e00, hA.e01, hB.e00, hB.e10]
    refine pe ?_ ?_
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
  · unfold qMul
    rw [sQ2, sQ2, hA.e00, hA.e01, hB.e01, hB.e11]
    refine pe ?_ ?_
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
  · unfold qMul
    rw [sQ2, sQ2, hA.e10, hA.e11, hB.e00, hB.e10]
    refine pe ?_ ?_
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
  · unfold qMul
    rw [sQ2, sQ2, hA.e10, hA.e11, hB.e01, hB.e11]
    refine pe ?_ ?_
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring
    · dsimp only [qm, dot, ad, sc, cr]
      lib_ring

theorem rep_star (A : CQ) (q : H4 Q) (hA : Rep A q) : Rep (qStar A) (qc ratR q) := by
  cases q with | mk q0 qv' =>
  cases qv' with | mk q1 q2 q3 =>
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qStar
    rw [hA.e00]
    rfl
  · unfold qStar
    rw [hA.e10]
    rfl
  · unfold qStar
    rw [hA.e01]
    exact pe (by
      show q2 = ratR.neg (ratR.neg q2)
      lib_ring) rfl
  · unfold qStar
    rw [hA.e11]
    rfl

/-! ## the links -/

/-- the quaternion of link b -/
def lq : List (Nat → Q) → Nat → H4 Q
  | [], _ => qo ratR
  | σ :: _, 0 => ⟨σ 0, ⟨σ 1, σ 2, σ 3⟩⟩
  | _ :: c, b + 1 => lq c b

theorem v0 (ρ : Nat → Q) (i : Nat) : evP ρ (mpV i) = ρ i := evP_V ρ i

theorem vn (ρ : Nat → Q) (i : Nat) : evP ρ (mpNeg (mpV i)) = ratR.neg (ρ i) := by
  rw [evP_neg, evP_V]
  rfl

theorem lq_un : ∀ (c : List (Nat → Q)) (b : Nat), UC c → qn ratR (lq c b) = ratR.one
  | [], _, _ => RectStokes.qo_un ratR
  | σ :: c, 0, h => by
    obtain ⟨ρ, hρ, e⟩ := h σ (List.Mem.head _)
    rw [e]
    show qn ratR ⟨evP ρ (mpV 0), ⟨evP ρ (mpV 1), evP ρ (mpV 2), evP ρ (mpV 3)⟩⟩ = ratR.one
    rw [v0, v0, v0, v0, ← hρ]
    show ratR.add (ratR.mul (ρ 0) (ρ 0)) (ratR.add (ratR.add (ratR.mul (ρ 1) (ρ 1)) (ratR.mul (ρ 2) (ρ 2))) (ratR.mul (ρ 3) (ρ 3))) =
      ratR.add (ratR.add (ratR.mul (ρ 0) (ρ 0)) (ratR.mul (ρ 1) (ρ 1))) (ratR.add (ratR.mul (ρ 2) (ρ 2)) (ratR.mul (ρ 3) (ρ 3)))
    lib_ring
  | _ :: c, b + 1, h => lq_un c b (fun σ hσ => h σ (List.Mem.tail _ hσ))

theorem val_cons (σ : Nat → Q) (c : List (Nat → Q)) (b r : Nat) : valOf 8 (σ :: c) ((b + 1) * 8 + r) = valOf 8 c (b * 8 + r) := by
  rw [show (b + 1) * 8 + r = b * 8 + r + 8 from by rw [Nat.succ_mul, Nat.add_right_comm]]
  show cond (Nat.blt (b * 8 + r + 8) 8) _ (valOf 8 c (b * 8 + r + 8 - 8)) = _
  rw [show Nat.blt (b * 8 + r + 8) 8 = false from rfl, LibNatSub.add_sub_r]
  rfl

/-- the eight entries of link b -/
theorem link_val : ∀ (c : List (Nat → Q)) (b : Nat), b < c.length → UC c →
    ∃ ρ : Nat → Q, lq c b = ⟨ρ 0, ⟨ρ 1, ρ 2, ρ 3⟩⟩ ∧ ∀ r, Nat.blt r 8 = true → valOf 8 c (b * 8 + r) = qv ρ r
  | [], b, h, _ => absurd h (Nat.not_succ_le_zero b)
  | σ :: c, 0, _, h => by
    obtain ⟨ρ, _, e⟩ := h σ (List.Mem.head _)
    refine ⟨ρ, ?_, fun r hr => ?_⟩
    · rw [e]
      show (⟨evP ρ (mpV 0), ⟨evP ρ (mpV 1), evP ρ (mpV 2), evP ρ (mpV 3)⟩⟩ : H4 Q) = _
      rw [v0, v0, v0, v0]
    · rw [Nat.zero_mul, Nat.zero_add]
      show cond (Nat.blt r 8) (σ r) _ = _
      rw [hr, e]
      rfl
  | σ :: c, b + 1, hb, h => by
    obtain ⟨ρ, h1, h2⟩ := link_val c b (Nat.lt_of_succ_lt_succ hb) (fun τ hτ => h τ (List.Mem.tail _ hτ))
    exact ⟨ρ, h1, fun r hr => (val_cons σ c b r).trans (h2 r hr)⟩

theorem rep_link (c : List (Nat → Q)) (b : Nat) (hb : b < c.length) (h : UC c) : Rep (evCM (valOf 8 c) (linkV 2 b)) (lq c b) := by
  obtain ⟨ρ, e, k⟩ := link_val c b hb h
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (evP (valOf 8 c) (mpV (b * 8 + 0)), evP (valOf 8 c) (mpV (b * 8 + 1))) = (ρ 0, ρ 1)
    rw [v0, v0, k 0 rfl, k 1 rfl]
    exact pe (v0 ρ 0) (v0 ρ 1)
  · show (evP (valOf 8 c) (mpV (b * 8 + 2)), evP (valOf 8 c) (mpV (b * 8 + 3))) = (ρ 2, ρ 3)
    rw [v0, v0, k 2 rfl, k 3 rfl]
    exact pe (v0 ρ 2) (v0 ρ 3)
  · show (evP (valOf 8 c) (mpV (b * 8 + 4)), evP (valOf 8 c) (mpV (b * 8 + 5))) = (ratR.neg (ρ 2), ρ 3)
    rw [v0, v0, k 4 rfl, k 5 rfl]
    exact pe (vn ρ 2) (v0 ρ 3)
  · show (evP (valOf 8 c) (mpV (b * 8 + 6)), evP (valOf 8 c) (mpV (b * 8 + 7))) = (ρ 0, ratR.neg (ρ 1))
    rw [v0, v0, k 6 rfl, k 7 rfl]
    exact pe (v0 ρ 0) (vn ρ 1)

/-- **the plaquette variable is the real part of the plaquette quaternion** -/
theorem wv_lq (c : List (Nat → Q)) (h : UC c) (i j m n : Nat) (hi : i < c.length) (hj : j < c.length) (hm : m < c.length) (hn : n < c.length) :
    evP (valOf 8 c) (wM 2 i j m n) = (qm ratR (qm ratR (qm ratR (lq c i) (lq c j)) (qc ratR (lq c m))) (qc ratR (lq c n))).w := by
  have r1 := rep_ext _ _ _ (ev_cmMul (valOf 8 c) 2 (linkV 2 i) (linkV 2 j)) (rep_mul _ _ _ _ (rep_link c i hi h) (rep_link c j hj h))
  have s1 := rep_ext _ _ _ (ev_cmStar (valOf 8 c) (linkV 2 m)) (rep_star _ _ (rep_link c m hm h))
  have s2 := rep_ext _ _ _ (ev_cmStar (valOf 8 c) (linkV 2 n)) (rep_star _ _ (rep_link c n hn h))
  have r2 := rep_ext _ _ _ (ev_cmMul (valOf 8 c) 2 _ _) (rep_mul _ _ _ _ r1 s1)
  have r3 := rep_ext _ _ _ (ev_cmMul (valOf 8 c) 2 _ _) (rep_mul _ _ _ _ r2 s2)
  have t : evP (valOf 8 c) (rtrM 2 (plaqM 2 i j m n)) = ratR.add (qm ratR (qm ratR (qm ratR (lq c i) (lq c j)) (qc ratR (lq c m))) (qc ratR (lq c n))).w
      (qm ratR (qm ratR (qm ratR (lq c i) (lq c j)) (qc ratR (lq c m))) (qc ratR (lq c n))).w := by
    refine (evP_sumR _ _ 2).trans ((sQ2 _).trans ?_)
    show ratR.add (evCM (valOf 8 c) (plaqM 2 i j m n) 0 0).1 (evCM (valOf 8 c) (plaqM 2 i j m n) 1 1).1 = _
    rw [show evCM (valOf 8 c) (plaqM 2 i j m n) 0 0 = _ from r3.e00, show evCM (valOf 8 c) (plaqM 2 i j m n) 1 1 = _ from r3.e11]
  unfold wM
  rw [LinkW.eM, LinkW.eA, evP_C, t]
  generalize (qm ratR (qm ratR (qm ratR (lq c i) (lq c j)) (qc ratR (lq c m))) (qc ratR (lq c n))).w = x
  have i2 : ratR.mul (ratR.add (nQ 2) (nQ 2)) (invQ (ratR.add (nQ 2) (nQ 2))) = ratR.one := mul_invQ _ (two_nQ_ne 2 (Nat.succ_pos 1))
  have n2 : nQ 2 = ratR.add ratR.one ratR.one := by
    rw [nQ_succ 1, nQ_succ 0]
    show ratR.add (ratR.add ratR.zero ratR.one) ratR.one = _
    lib_ring
  generalize invQ (ratR.add (nQ 2) (nQ 2)) = y at i2 ⊢
  rw [n2] at i2
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) y) x) (by lib_ring) ?_
  rw [i2]
  exact ratR.one_mul _

/-! ## the bound at a configuration -/

section
variable (k : Nat) (c : List (Nat → Q)) (hl : c.length = nL k) (h : UC c)

/-- the field of the configuration -/
def fld (z : St) (μ : Nat) : H4 Q := lq c (idx k z μ)

include hl h in
theorem pl_wv (z : St) (p : Nat × Nat) (hz : InB k z) (hp : p ∈ pls) : (PL k (fld k c) z p).w = ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p) := by
  have h4 : p.1 < 4 ∧ p.2 < 4 := pls_all (fun p => p.1 < 4 ∧ p.2 < 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p hp
  have w := wv_lq c h (idx k z p.1) (idx k (up k z p.1) p.2) (idx k (up k z p.2) p.1) (idx k z p.2)
    (by rw [hl]; exact idx_lt k _ _ hz h4.1) (by rw [hl]; exact idx_lt k _ _ (up_in k z hz _) h4.2)
    (by rw [hl]; exact idx_lt k _ _ (up_in k z hz _) h4.1) (by rw [hl]; exact idx_lt k _ _ hz h4.2)
  exact congrArg (ratR.mul (sg FF z p)) w.symm

include hl h in
/-- **the action of the doubly twisted box is at least 2/3 at every unit configuration** -/
theorem act_pt : ratO.le (ratR.add ratR.one ratR.one)
    (thr ratR (SS k (fun z p => ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p)))))) := by
  have a := act_low k (fld k c) (fun _ _ => lq_un c _ h)
  rw [SS_ext k _ _ (fun z p hz hp => congrArg (fun x => ratR.add ratR.one (ratR.neg x)) (pl_wv k c hl h z p hz hp))] at a
  exact a

/-- the number of plaquettes -/
def nP : Q := SS k (fun _ _ => ratR.one)

theorem sl_neg {A : Type} (f : A → Q) : ∀ l : List A, sl (fun a => ratR.neg (f a)) l = ratR.neg (sl f l)
  | [] => by
    show ratR.zero = ratR.neg ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (ratR.neg (f a)) (sl (fun a => ratR.neg (f a)) l) = ratR.neg (ratR.add (f a) (sl f l))
    rw [sl_neg f l]
    lib_ring

theorem ss_neg (f : St → Nat × Nat → Q) : SS k (fun z p => ratR.neg (f z p)) = ratR.neg (SS k f) :=
  (sl_ext _ _ _ (fun _ _ => sl_neg _ _)).trans (sl_neg _ _)

include hl h in
/-- **3 Σ s_p w_p + 2 ≤ 3 (number of plaquettes)** -/
theorem sum_pt : ratO.le (ratR.add (thr ratR (SS k (fun z p => ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p)))) (ratR.add ratR.one ratR.one)) (thr ratR (nP k)) := by
  have a := act_pt k c hl h
  rw [SS_add k (fun _ _ => ratR.one) (fun z p => ratR.neg (ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p))), ss_neg] at a
  change ratO.le _ (thr ratR (ratR.add (nP k) _)) at a
  generalize SS k (fun z p => ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p)) = S at a ⊢
  generalize nP k = N at a ⊢
  unfold thr at a ⊢
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ a) (by lib_ring)

end

end UnitAct

#print axioms UnitAct.rep_mul
#print axioms UnitAct.link_val
#print axioms UnitAct.wv_lq
#print axioms UnitAct.act_pt
#print axioms UnitAct.sum_pt
