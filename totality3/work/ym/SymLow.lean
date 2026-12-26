/-
  ym/SymLow — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the action of the doubly twisted box with arbitrary sides from below.
  The argument of ym/BoxFlux for the boxes of ym/GBox, with the area A_p of every plane kept and the best constant of ym/GapTwo.
    loop_tau     the signed commutator defect of the holonomies in the plane p is at most A_p times the action of the section
    box_low      **Σ_p A_p² S_p ≥ 2 V**, S_p the action in the plane p, V the number of sites, for all sides
    sym_low      **on the box L, L, L, L with L = 2^k the action of every field of unit quaternions is at least 2**
  Status: a limit of this method.  The constant 2 of ym/GapTwo is attained by four quaternions with a = b = 1, so the commutator defects
  of the holonomies at one site give no more; the measured minimum of the action (double precision) is near π².
  Lean 4 core only, no axioms.
-/
import ym.BoxFlux
import ym.GapTwo
import ym.SymBg

namespace SymLow

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing TwistBox
open TwistGap (H4 qm qc qn tau)
open SheetSum (df qo)
open RectStokes (qs pa pb pq sg1 sg2 sd1 sd2 lp)
open RpPlaq (sl sl_ext sl_add sl_swap sl_rg pls_all sum_inc)
open BoxFlux (itr itr_per pr pr_ext pr_circle sgn sgn_sq FF ep nadd sl_nn sl_le sl_mul sl_con df_nn sg_sq tau_swap)
open GBox (nx InS nx_in stG stG_in)
open SU2Char (cN cN_add)

/-- the sides -/
def sd (s : St) : Nat → Nat
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | _ + 3 => s.2.2.2

/-- the area of the plane p -/
def Ar (s : St) (p : Nat × Nat) : Nat := sd s p.1 * sd s p.2

def sh (s : St) (μ : Nat) : Nat → St → St
  | 0, z => z
  | i + 1, z => nx s (sh s μ i z) μ

theorem sh_in (s : St) (μ : Nat) (z : St) (h : InS s z) : ∀ i, InS s (sh s μ i z)
  | 0 => h
  | i + 1 => nx_in s _ (sh_in s μ z h i) μ

theorem sh0 (s : St) (z : St) : ∀ i, sh s 0 i z = (itr s.1 i z.1, z.2.1, z.2.2.1, z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => nx s y 0) (sh0 s z i)
theorem sh1 (s : St) (z : St) : ∀ i, sh s 1 i z = (z.1, itr s.2.1 i z.2.1, z.2.2.1, z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => nx s y 1) (sh1 s z i)
theorem sh2 (s : St) (z : St) : ∀ i, sh s 2 i z = (z.1, z.2.1, itr s.2.2.1 i z.2.2.1, z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => nx s y 2) (sh2 s z i)
theorem sh3 (s : St) (z : St) : ∀ i, sh s 3 i z = (z.1, z.2.1, z.2.2.1, itr s.2.2.2 i z.2.2.2)
  | 0 => rfl
  | i + 1 => congrArg (fun y => nx s y 3) (sh3 s z i)

theorem per0 (s : St) (z : St) (h : InS s z) : sh s 0 (sd s 0) z = z :=
  (sh0 s z _).trans (congrArg (fun a => (a, z.2.1, z.2.2.1, z.2.2.2)) (itr_per _ _ h.1))
theorem per1 (s : St) (z : St) (h : InS s z) : sh s 1 (sd s 1) z = z :=
  (sh1 s z _).trans (congrArg (fun a => (z.1, a, z.2.2.1, z.2.2.2)) (itr_per _ _ h.2.1))
theorem per2 (s : St) (z : St) (h : InS s z) : sh s 2 (sd s 2) z = z :=
  (sh2 s z _).trans (congrArg (fun a => (z.1, z.2.1, a, z.2.2.2)) (itr_per _ _ h.2.2.1))
theorem per3 (s : St) (z : St) (h : InS s z) : sh s 3 (sd s 3) z = z :=
  (sh3 s z _).trans (congrArg (fun a => (z.1, z.2.1, z.2.2.1, a)) (itr_per _ _ h.2.2.2))

theorem per_l (s : St) (z : St) (h : InS s z) : ∀ p, p ∈ pls → sh s p.1 (sd s p.1) z = z :=
  pls_all (fun p => sh s p.1 (sd s p.1) z = z) (per0 s z h) (per0 s z h) (per0 s z h) (per1 s z h) (per1 s z h) (per2 s z h)
theorem per_r (s : St) (z : St) (h : InS s z) : ∀ p, p ∈ pls → sh s p.2 (sd s p.2) z = z :=
  pls_all (fun p => sh s p.2 (sd s p.2) z = z) (per1 s z h) (per2 s z h) (per3 s z h) (per2 s z h) (per3 s z h) (per3 s z h)

theorem nx_comm (s : St) : ∀ p, p ∈ pls → ∀ z : St, nx s (nx s z p.1) p.2 = nx s (nx s z p.2) p.1 :=
  pls_all (fun p => ∀ z : St, nx s (nx s z p.1) p.2 = nx s (nx s z p.2) p.1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem sh_nx (s : St) (μ ν : Nat) (h : ∀ z : St, nx s (nx s z μ) ν = nx s (nx s z ν) μ) (z : St) : ∀ j, sh s ν j (nx s z μ) = nx s (sh s ν j z) μ
  | 0 => rfl
  | j + 1 => (congrArg (fun y => nx s y ν) (sh_nx s μ ν h z j)).trans (h _)

/-- the sign over a full section is met once -/
theorem sign_sec (s : St) (x : St) (hx : InS s x) : ∀ p, p ∈ pls →
    pr (fun i => pr (fun j => sg FF (sh s p.2 j (sh s p.1 i x)) p) (sd s p.2)) (sd s p.1) = ep p := by
  have K : ∀ (c : Bool) (n t a b : Nat), a < n → b < t →
      pr (fun i => pr (fun j => sgn (c && (Nat.beq (itr n i a) 0 && Nat.beq (itr t j b) 0))) t) n = sgn c := fun c n t a b ha hb => by
    refine (pr_ext _ (fun i => sgn (c && Nat.beq (itr n i a) 0)) n (fun i _ => ?_)).trans (pr_circle c n a ha)
    refine (pr_ext _ (fun j => sgn ((c && Nat.beq (itr n i a) 0) && Nat.beq (itr t j b) 0)) t (fun j _ => ?_)).trans (pr_circle _ t b hb)
    cases c <;> rfl
  have E : ∀ (p : Nat × Nat) (n t a b : Nat), a < n → b < t → (∀ i j, co (sh s p.2 j (sh s p.1 i x)) p.1 = itr n i a) →
      (∀ i j, co (sh s p.2 j (sh s p.1 i x)) p.2 = itr t j b) →
      pr (fun i => pr (fun j => sg FF (sh s p.2 j (sh s p.1 i x)) p) t) n = ep p := fun p n t a b ha hb h1 h2 => by
    refine Eq.trans (pr_ext _ _ n (fun i _ => pr_ext _ _ t (fun j _ => ?_))) (K (inF p FF) n t a b ha hb)
    show sgn (inF p FF && (Nat.beq (co (sh s p.2 j (sh s p.1 i x)) p.1) 0 && Nat.beq (co (sh s p.2 j (sh s p.1 i x)) p.2) 0)) = _
    rw [h1, h2]
  exact pls_all (fun p => pr (fun i => pr (fun j => sg FF (sh s p.2 j (sh s p.1 i x)) p) (sd s p.2)) (sd s p.1) = ep p)
    (E (0, 1) _ _ x.1 x.2.1 hx.1 hx.2.1 (fun i j => by show co (sh s 1 j (sh s 0 i x)) 0 = _; rw [sh1, sh0]; rfl) (fun i j => by show co (sh s 1 j (sh s 0 i x)) 1 = _; rw [sh1, sh0]; rfl))
    (E (0, 2) _ _ x.1 x.2.2.1 hx.1 hx.2.2.1 (fun i j => by show co (sh s 2 j (sh s 0 i x)) 0 = _; rw [sh2, sh0]; rfl) (fun i j => by show co (sh s 2 j (sh s 0 i x)) 2 = _; rw [sh2, sh0]; rfl))
    (E (0, 3) _ _ x.1 x.2.2.2 hx.1 hx.2.2.2 (fun i j => by show co (sh s 3 j (sh s 0 i x)) 0 = _; rw [sh3, sh0]; rfl) (fun i j => by show co (sh s 3 j (sh s 0 i x)) 3 = _; rw [sh3, sh0]; rfl))
    (E (1, 2) _ _ x.2.1 x.2.2.1 hx.2.1 hx.2.2.1 (fun i j => by show co (sh s 2 j (sh s 1 i x)) 1 = _; rw [sh2, sh1]; rfl) (fun i j => by show co (sh s 2 j (sh s 1 i x)) 2 = _; rw [sh2, sh1]; rfl))
    (E (1, 3) _ _ x.2.1 x.2.2.2 hx.2.1 hx.2.2.2 (fun i j => by show co (sh s 3 j (sh s 1 i x)) 1 = _; rw [sh3, sh1]; rfl) (fun i j => by show co (sh s 3 j (sh s 1 i x)) 3 = _; rw [sh3, sh1]; rfl))
    (E (2, 3) _ _ x.2.2.1 x.2.2.2 hx.2.2.1 hx.2.2.2 (fun i j => by show co (sh s 3 j (sh s 2 i x)) 2 = _; rw [sh3, sh2]; rfl) (fun i j => by show co (sh s 3 j (sh s 2 i x)) 3 = _; rw [sh3, sh2]; rfl))

/-! ## sums over the sites -/

theorem sl_ss {A : Type} (f : A → Q) : ∀ l : List A, sl f l = LatKer.ss f l
  | [] => rfl
  | a :: l => congrArg (ratR.add (f a)) (sl_ss f l)

theorem nest (s : St) (g : St → Q) :
    sl g (stG s) = sl (fun a => sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) (rg s.1) := by
  rw [sl_ss, GBox.ss_st, ← sl_ss]
  refine sl_ext _ _ _ (fun a _ => ?_)
  rw [← sl_ss]
  refine sl_ext _ _ _ (fun b _ => ?_)
  rw [← sl_ss]
  refine sl_ext _ _ _ (fun c _ => ?_)
  rw [← sl_ss]

/-- the number of sites -/
def vol (s : St) : Nat := s.1 * (s.2.1 * (s.2.2.1 * s.2.2.2))

theorem sts_con (s : St) (c : Q) : sl (fun _ => c) (stG s) = ratR.mul (cN ratR (vol s)) c := by
  rw [nest]
  show sl (fun _ => sl (fun _ => sl (fun _ => sl (fun _ => c) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) (rg s.1) = _
  rw [sl_con, sl_con, sl_con, sl_con]
  unfold vol
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  lib_ring

theorem sum_nx (s : St) (g : St → Q) : ∀ μ, sl (fun z => g (nx s z μ)) (stG s) = sl g (stG s)
  | 0 => (nest s _).trans ((sum_inc (fun a => sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) s.1).trans (nest s g).symm)
  | 1 => (nest s _).trans ((sl_ext _ _ _ (fun a _ => sum_inc (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) s.2.1)).trans (nest s g).symm)
  | 2 => (nest s _).trans ((sl_ext _ _ _ (fun a _ => sl_ext _ _ _ (fun b _ => sum_inc (fun c => sl (fun d => g (a, b, c, d)) (rg s.2.2.2)) s.2.2.1))).trans (nest s g).symm)
  | _ + 3 => (nest s _).trans ((sl_ext _ _ _ (fun a _ => sl_ext _ _ _ (fun b _ => sl_ext _ _ _ (fun c _ => sum_inc (fun d => g (a, b, c, d)) s.2.2.2)))).trans (nest s g).symm)

theorem sum_sh (s : St) (μ : Nat) : ∀ (i : Nat) (g : St → Q), sl (fun z => g (sh s μ i z)) (stG s) = sl g (stG s)
  | 0, _ => rfl
  | i + 1, g => (sum_sh s μ i (fun z => g (nx s z μ))).trans (sum_nx s g μ)

/-! ## the bound -/

section
variable (s : St) (u : St → Nat → H4 Q)

/-- the signed plaquette -/
def PL (z : St) (p : Nat × Nat) : H4 Q :=
  qs ratR (sg FF z p) (qm ratR (qm ratR (qm ratR (u z p.1) (u (nx s z p.1) p.2)) (qc ratR (u (nx s z p.2) p.1))) (qc ratR (u z p.2)))

/-- the holonomy from x in direction μ, m steps -/
def ho (μ : Nat) (x : St) : Nat → H4 Q
  | 0 => qo ratR
  | m + 1 => qm ratR (ho μ x m) (u (sh s μ m x) μ)

/-- the action on the full section through x -/
def Rx (x : St) (p : Nat × Nat) : Q :=
  sl (fun i => sl (fun j => df ratR (PL s u (sh s p.2 j (sh s p.1 i x)) p)) (rg (sd s p.2))) (rg (sd s p.1))

theorem Rx_nn (x : St) (p : Nat × Nat) : ratO.le ratR.zero (Rx s u x p) := sl_nn _ (fun _ => sl_nn _ (fun _ => df_nn _) _) _

variable (hu : ∀ z μ, qn ratR (u z μ) = ratR.one)

include hu in
theorem ho_un (μ : Nat) (x : St) : ∀ m, qn ratR (ho s u μ x m) = ratR.one
  | 0 => RectStokes.qo_un ratR
  | m + 1 => RectStokes.un_mul ratR _ _ (ho_un μ x m) (hu _ _)

include hu in
/-- **the signed commutator of two holonomies against the action of the section** -/
theorem loop_df (x : St) (hx : InS s x) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (df ratR (qs ratR (ep p) (qm ratR (qm ratR (qm ratR (ho s u p.1 x (sd s p.1)) (ho s u p.2 x (sd s p.2)))
      (qc ratR (ho s u p.1 x (sd s p.1)))) (qc ratR (ho s u p.2 x (sd s p.2))))))
      (ratR.mul (cN ratR (Ar s p)) (Rx s u x p)) := by
  let a : Nat → Nat → H4 Q := fun i j => u (sh s p.2 j (sh s p.1 i x)) p.1
  let b : Nat → Nat → H4 Q := fun i j => u (sh s p.2 j (sh s p.1 i x)) p.2
  let σ : Nat → Nat → Q := fun i j => sg FF (sh s p.2 j (sh s p.1 i x)) p
  have r := RectStokes.rect_df ratR a b σ (fun _ _ => hu _ _) (fun _ _ => hu _ _) (fun _ _ => sg_sq _ _) ratO (sd s p.1) (sd s p.2)
  have ea : ∀ j, (∀ i, sh s p.2 j (sh s p.1 i x) = sh s p.1 i x) → ∀ m, pa ratR a j m = ho s u p.1 x m := fun j hj m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      show qm ratR (pa ratR a j m) (u (sh s p.2 j (sh s p.1 m x)) p.1) = qm ratR (ho s u p.1 x m) (u (sh s p.1 m x) p.1)
      rw [ih, hj]
  have eb : ∀ i, sh s p.1 i x = x → ∀ n, pb ratR b i n = ho s u p.2 x n := fun i hi n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show qm ratR (pb ratR b i n) (u (sh s p.2 n (sh s p.1 i x)) p.2) = qm ratR (ho s u p.2 x n) (u (sh s p.2 n x) p.2)
      rw [ih, hi]
  have e1 : sg2 ratR σ (sd s p.2) (sd s p.1) = ep p := by
    have i1 : ∀ i n, sg1 ratR σ i n = pr (fun j => σ i j) n := fun i n => by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun y => ratR.mul y (σ i n)) ih
    have i2 : ∀ n m, sg2 ratR σ n m = pr (fun i => pr (fun j => σ i j) n) m := fun n m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        show ratR.mul (sg1 ratR σ m n) (sg2 ratR σ n m) = ratR.mul (pr (fun i => pr (fun j => σ i j) n) m) (pr (fun j => σ m j) n)
        rw [ih, i1, ratR.mul_comm]
    exact (i2 _ _).trans (sign_sec s x hx p hp)
  have e2 : sd2 ratR a b σ (sd s p.2) (sd s p.1) = Rx s u x p := by
    have q : ∀ i j, pq ratR a b σ i j = PL s u (sh s p.2 j (sh s p.1 i x)) p := fun i j => by
      show qs ratR _ (qm ratR (qm ratR (qm ratR _ (u (sh s p.2 j (nx s (sh s p.1 i x) p.1)) p.2)) _) _) = _
      rw [sh_nx s p.1 p.2 (nx_comm s p hp)]
      rfl
    have i1 : ∀ i n, sd1 ratR a b σ i n = sl (fun j => df ratR (PL s u (sh s p.2 j (sh s p.1 i x)) p)) (rg n) := fun i n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        show ratR.add (sd1 ratR a b σ i n) (df ratR (pq ratR a b σ i n)) = ratR.add (df ratR (PL s u (sh s p.2 n (sh s p.1 i x)) p)) (sl _ (rg n))
        rw [ih, q, ratR.add_comm]
    have i2 : ∀ n m, sd2 ratR a b σ n m = sl (fun i => sl (fun j => df ratR (PL s u (sh s p.2 j (sh s p.1 i x)) p)) (rg n)) (rg m) := fun n m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        show ratR.add (sd1 ratR a b σ m n) (sd2 ratR a b σ n m) = ratR.add (sl _ (rg n)) (sl _ (rg m))
        rw [ih, i1]
    exact i2 _ _
  have e3 : lp ratR a b (sd s p.1) (sd s p.2) = qm ratR (qm ratR (qm ratR (ho s u p.1 x (sd s p.1)) (ho s u p.2 x (sd s p.2)))
      (qc ratR (ho s u p.1 x (sd s p.1)))) (qc ratR (ho s u p.2 x (sd s p.2))) := by
    unfold lp
    rw [ea 0 (fun _ => rfl), ea (sd s p.2) (fun i => per_r s _ (sh_in s p.1 x hx i) p hp), eb _ (per_l s x hx p hp), eb 0 rfl]
  rw [e1, e2, e3] at r
  exact r

include hu in
/-- the defect in terms of τ -/
theorem loop_tau (x : St) (hx : InS s x) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul (ep p) (tau ratR (ho s u p.1 x (sd s p.1)) (ho s u p.2 x (sd s p.2))))))
      (ratR.add ratR.one (ratR.neg (ratR.mul (ep p) (tau ratR (ho s u p.1 x (sd s p.1)) (ho s u p.2 x (sd s p.2)))))))
      (ratR.mul (cN ratR (Ar s p)) (Rx s u x p)) := by
  have l := loop_df s u hu x hx p hp
  have h1 := ho_un s u hu p.1 x (sd s p.1)
  have h2 := ho_un s u hu p.2 x (sd s p.2)
  generalize ho s u p.1 x (sd s p.1) = a at l h1 ⊢
  generalize ho s u p.2 x (sd s p.2) = b at l h2 ⊢
  have hun : qn ratR (qs ratR (ep p) (qm ratR (qm ratR (qm ratR a b) (qc ratR a)) (qc ratR b))) = ratR.one := by
    rw [RectStokes.qn_qs, show ratR.mul (ep p) (ep p) = ratR.one from sgn_sq _,
      RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ h1 h2) (by rw [RectStokes.qn_qc, h1])) (by rw [RectStokes.qn_qc, h2])]
    exact ratR.one_mul _
  rw [SheetSum.df_unit ratR _ hun, RectStokes.qm_assoc ratR (qm ratR a b)] at l
  exact l

/-- 4 -/
def fo : Q := TwistGap.dbl ratR (TwistGap.dbl ratR ratR.one)

include hu in
/-- **the six sections through a site cannot all have small action** -/
theorem site_low (x : St) (hx : InS s x) : ratO.le fo (sl (fun p => ratR.mul (cN ratR (Ar s p)) (Rx s u x p)) pls) := by
  have P1 : (0, 1) ∈ pls := List.Mem.head _
  have P2 : (0, 2) ∈ pls := List.Mem.tail _ (List.Mem.head _)
  have P3 : (0, 3) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have P4 : (1, 2) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have P5 : (1, 3) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have P6 : (2, 3) ∈ pls := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have l1 := UVRec.to_sub ratR ratO _ _ (loop_tau s u hu x hx (0, 1) P1)
  have l2 := UVRec.to_sub ratR ratO _ _ (loop_tau s u hu x hx (0, 2) P2)
  have l3 := UVRec.to_sub ratR ratO _ _ (loop_tau s u hu x hx (0, 3) P3)
  have l4 := UVRec.to_sub ratR ratO _ _ (loop_tau s u hu x hx (1, 2) P4)
  have l5 := UVRec.to_sub ratR ratO _ _ (loop_tau s u hu x hx (1, 3) P5)
  have l6 := UVRec.to_sub ratR ratO _ _ (loop_tau s u hu x hx (2, 3) P6)
  rw [show ep (0, 1) = ratR.one from rfl] at l1
  rw [show ep (0, 2) = ratR.one from rfl] at l2
  rw [show ep (0, 3) = ratR.neg ratR.one from rfl] at l3
  rw [show ep (1, 2) = ratR.neg ratR.one from rfl] at l4
  rw [show ep (1, 3) = ratR.one from rfl] at l5
  rw [show ep (2, 3) = ratR.one from rfl] at l6
  have g := UVRec.to_sub ratR ratO _ _ (GapTwo.gap2 ratR ratO (ho s u 0 x (sd s 0)) (ho s u 3 x (sd s 3)) (ho s u 1 x (sd s 1)) (ho s u 2 x (sd s 2))
    (ho_un s u hu _ _ _) (ho_un s u hu _ _ _) (ho_un s u hu _ _ _) (ho_un s u hu _ _ _))
  unfold GapTwo.six at g
  rw [tau_swap (ho s u 3 x (sd s 3)) (ho s u 1 x (sd s 1)), tau_swap (ho s u 3 x (sd s 3)) (ho s u 2 x (sd s 2))] at g
  show ratO.le fo (ratR.add _ (ratR.add _ (ratR.add _ (ratR.add _ (ratR.add _ (ratR.add _ ratR.zero))))))
  dsimp only at l1 l2 l3 l4 l5 l6 ⊢
  generalize tau ratR (ho s u 0 x (sd s 0)) (ho s u 1 x (sd s 1)) = t1 at *
  generalize tau ratR (ho s u 0 x (sd s 0)) (ho s u 2 x (sd s 2)) = t2 at *
  generalize tau ratR (ho s u 0 x (sd s 0)) (ho s u 3 x (sd s 3)) = t3 at *
  generalize tau ratR (ho s u 1 x (sd s 1)) (ho s u 2 x (sd s 2)) = t4 at *
  generalize tau ratR (ho s u 1 x (sd s 1)) (ho s u 3 x (sd s 3)) = t5 at *
  generalize tau ratR (ho s u 2 x (sd s 2)) (ho s u 3 x (sd s 3)) = t6 at *
  generalize ratR.mul (cN ratR (Ar s (0, 1))) (Rx s u x (0, 1)) = X1 at *
  generalize ratR.mul (cN ratR (Ar s (0, 2))) (Rx s u x (0, 2)) = X2 at *
  generalize ratR.mul (cN ratR (Ar s (0, 3))) (Rx s u x (0, 3)) = X3 at *
  generalize ratR.mul (cN ratR (Ar s (1, 2))) (Rx s u x (1, 2)) = X4 at *
  generalize ratR.mul (cN ratR (Ar s (1, 3))) (Rx s u x (1, 3)) = X5 at *
  generalize ratR.mul (cN ratR (Ar s (2, 3))) (Rx s u x (2, 3)) = X6 at *
  refine UVRec.of_cert ratR ratO _ _ _ (nadd _ _ (nadd _ _ (nadd _ _ l1 l2) (nadd _ _ l3 l4)) (nadd _ _ (nadd _ _ l5 l6) (nadd _ _ g g))) ?_
  unfold fo TwistGap.dbl
  lib_ring

/-- the sum of the sections over all sites -/
theorem sum_Rx (p : Nat × Nat) : sl (fun x => Rx s u x p) (stG s) = ratR.mul (cN ratR (Ar s p)) (sl (fun z => df ratR (PL s u z p)) (stG s)) := by
  unfold Rx
  refine (sl_swap (fun (x : St) (i : Nat) => sl (fun j => df ratR (PL s u (sh s p.2 j (sh s p.1 i x)) p)) (rg (sd s p.2))) (rg (sd s p.1)) (stG s)).trans ?_
  refine (sl_ext _ (fun _ => ratR.mul (cN ratR (sd s p.2)) (sl (fun z => df ratR (PL s u z p)) (stG s))) _ (fun i _ => ?_)).trans ?_
  · refine (sl_swap (fun (x : St) (j : Nat) => df ratR (PL s u (sh s p.2 j (sh s p.1 i x)) p)) (rg (sd s p.2)) (stG s)).trans ?_
    refine (sl_ext _ (fun _ => sl (fun z => df ratR (PL s u z p)) (stG s)) _ (fun j _ => ?_)).trans (sl_con _ _)
    exact (sum_sh s p.1 i (fun z => df ratR (PL s u (sh s p.2 j z) p))).trans (sum_sh s p.2 j (fun z => df ratR (PL s u z p)))
  · unfold Ar
    rw [sl_con, SU2CharExp.cN_mul]
    lib_ring

include hu in
theorem PL_un (z : St) (p : Nat × Nat) : qn ratR (PL s u z p) = ratR.one := by
  unfold PL
  rw [RectStokes.qn_qs, sg_sq, RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (hu _ _) (hu _ _)) (by rw [RectStokes.qn_qc, hu])) (by rw [RectStokes.qn_qc, hu])]
  exact ratR.one_mul _

/-- the action in the plane p -/
def Sp (p : Nat × Nat) : Q := sl (fun z => ratR.add ratR.one (ratR.neg (PL s u z p).w)) (stG s)

include hu in
/-- **the bound for all sides** -/
theorem box_low : ratO.le (ratR.mul (cN ratR (vol s)) (TwistGap.dbl ratR ratR.one)) (sl (fun p => ratR.mul (cN ratR (Ar s p)) (ratR.mul (cN ratR (Ar s p)) (Sp s u p))) pls) := by
  have s1 := sl_le (fun _ => fo) _ (stG s) (fun x hx => site_low s u hu x (stG_in s x hx))
  have e : ∀ p, sl (fun z => df ratR (PL s u z p)) (stG s) = ratR.add (Sp s u p) (Sp s u p) := fun p =>
    (sl_ext _ _ _ (fun z _ => SheetSum.df_unit ratR _ (PL_un s u hu z p))).trans (sl_add _ _ _)
  have s2 : sl (fun x => sl (fun p => ratR.mul (cN ratR (Ar s p)) (Rx s u x p)) pls) (stG s) =
      ratR.add (sl (fun p => ratR.mul (cN ratR (Ar s p)) (ratR.mul (cN ratR (Ar s p)) (Sp s u p))) pls) (sl (fun p => ratR.mul (cN ratR (Ar s p)) (ratR.mul (cN ratR (Ar s p)) (Sp s u p))) pls) := by
    rw [sl_swap (fun (x : St) (p : Nat × Nat) => ratR.mul (cN ratR (Ar s p)) (Rx s u x p)) pls (stG s), ← sl_add]
    refine sl_ext _ _ _ (fun p _ => ?_)
    rw [sl_mul, sum_Rx, e]
    lib_ring
  rw [sts_con, s2] at s1
  have s3 := UVRec.to_sub ratR ratO _ _ s1
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 2 (Nat.succ_pos 1))
  generalize sl (fun p => ratR.mul (cN ratR (Ar s p)) (ratR.mul (cN ratR (Ar s p)) (Sp s u p))) pls = S at *
  refine ratO.le_trans _ _ _ s3 (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _
  unfold fo TwistGap.dbl
  lib_ring

/-- the action of the box -/
def TA : Q := sl (fun z => sl (fun p => ratR.add ratR.one (ratR.neg (PL s u z p).w)) pls) (stG s)

theorem ta_sp : TA s u = sl (fun p => Sp s u p) pls := sl_swap (fun (z : St) (p : Nat × Nat) => ratR.add ratR.one (ratR.neg (PL s u z p).w)) pls (stG s)

end

/-! ## the symmetric box -/

/-- **the action of the doubly twisted symmetric box is at least 2, for every k** -/
theorem sym_low (k : Nat) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ratO.le (TwistGap.dbl ratR ratR.one) (TA (GainBox.qb k) u) := by
  have h := box_low (GainBox.qb k) u hu
  have a : ∀ p, p ∈ pls → Ar (GainBox.qb k) p = 2 ^ k * 2 ^ k := pls_all (fun p => Ar (GainBox.qb k) p = 2 ^ k * 2 ^ k) rfl rfl rfl rfl rfl rfl
  have v : vol (GainBox.qb k) = (2 ^ k * 2 ^ k) * (2 ^ k * 2 ^ k) := by
    show 2 ^ k * (2 ^ k * (2 ^ k * 2 ^ k)) = _
    generalize 2 ^ k = t
    lib_nat
  rw [ta_sp]
  rw [sl_ext _ (fun p => ratR.mul (cN ratR (2 ^ k * 2 ^ k)) (ratR.mul (cN ratR (2 ^ k * 2 ^ k)) (Sp (GainBox.qb k) u p))) _ (fun p hp => by rw [a p hp]), sl_mul, sl_mul, v,
    SU2CharExp.cN_mul ratR (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k)] at h
  have n1 : 1 ≤ 2 ^ k * 2 ^ k := Nat.mul_pos (RpBox.p2 k) (RpBox.p2 k)
  have h' := UVRec.to_sub ratR ratO _ _ h
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos _ n1)
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos _ n1)
  generalize sl (fun p => Sp (GainBox.qb k) u p) pls = S at *
  generalize cN ratR (2 ^ k * 2 ^ k) = A at *
  exact ratO.le_trans _ _ _ h' (R2aAbs.leq ratR ratO _ _ (by lib_ring))

end SymLow

#print axioms SymLow.sign_sec
#print axioms SymLow.loop_tau
#print axioms SymLow.site_low
#print axioms SymLow.sum_Rx
#print axioms SymLow.box_low
#print axioms SymLow.sym_low
