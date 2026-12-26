/-
  ym/PlaqMean — T45, CL1-b3 step 4b, route (4): the insertion of the action is the volume times the insertions of six plaquettes.
    act_sh     the action of the shifted link variables is the action, for signs that do not change under the shift
    mn_sum     the insertion of the action (ym/BetaTan) is the sum of the insertions qp z p of the plaquettes (z, p)
    q_shift    **qp (z + i) p = qp z p**: the periodic box is invariant under the shift by one site in each direction
    mn_vol     **so the insertion of the action is the number of sites times the sum of qp 0 p over the six planes p**
    md_plaq    the condition Md of ym/BetaTan from A qA(p) ≤ u qB(p) + d B for each plane p, with D = 6 d (number of sites)
    PlaqClose  for closed boxes such a d exists with 6 d (number of sites) ≤ C log(side) (open)
    mean_plaq  **PlaqClose gives MeanGap**;  one_plaq: hence OneCell
  So what is open is a comparison of the mean of one plaquette in the half and in the full box, up to C log(side) / volume.
  Status: PlaqClose is not proved here.  Lean 4 core only, no axioms.
-/
import ym.BetaTan

namespace PlaqMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open TwistGap UnitAct
open TwistBox (St YL inc inc_lt rg rg_lt fm mem_fm pls sg pls_lt)
open ExpRat (cfQ)
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open BetaTan (mn mP Mh Mf Md MeanGap)

/-! ## the shift of one side -/

def dc (s : Nat) : Nat → Nat
  | 0 => s - 1
  | x + 1 => x

theorem inc_dc : ∀ s x, x < s → inc s (dc s x) = x
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | n + 1, 0, _ => if_pos rfl
  | n + 1, x + 1, h => if_neg (fun e : x + 1 = n + 1 => by
    rw [e] at h
    exact Nat.lt_irrefl _ h)

theorem dc_lt : ∀ s x, x < s → dc s x < s
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | n + 1, 0, _ => Nat.lt_succ_self n
  | n + 1, x + 1, h => Nat.lt_of_succ_lt h

theorem inc_of (s x : Nat) (h : x + 1 < s) : inc s x = x + 1 := if_neg (fun e => by
  rw [e] at h
  exact Nat.lt_irrefl _ h)

theorem dc_inc (s x : Nat) (h : x < s) : dc s (inc s x) = x := by
  cases Nat.lt_or_ge (x + 1) s with
  | inl g =>
    rw [inc_of s x g]
    rfl
  | inr g =>
    have e : x + 1 = s := Nat.le_antisymm h g
    subst e
    rw [show inc (x + 1) x = 0 from if_pos rfl]
    rfl

/-- a sum over all sites of a side, from the other end -/
theorem ss_low (f : Nat → Q) : ∀ n, ss f (rg (n + 1)) = ratR.add (ss (fun x => f (x + 1)) (rg n)) (f 0)
  | 0 => by
    show ratR.add (f 0) ratR.zero = ratR.add ratR.zero (f 0)
    lib_ring
  | n + 1 => by
    show ratR.add (f (n + 1)) (ss f (rg (n + 1))) = ratR.add (ratR.add (f (n + 1)) (ss (fun x => f (x + 1)) (rg n))) (f 0)
    rw [ss_low f n]
    lib_ring

/-- the sum over a side does not change under the shift -/
theorem rot (f : Nat → Q) : ∀ n, ss (fun x => f (inc n x)) (rg n) = ss f (rg n)
  | 0 => rfl
  | n + 1 => by
    rw [ss_low f n]
    show ratR.add (f (inc (n + 1) n)) (ss (fun x => f (inc (n + 1) x)) (rg n)) = _
    rw [show inc (n + 1) n = 0 from if_pos rfl, ss_ext (fun x => f (inc (n + 1) x)) (fun x => f (x + 1)) (rg n) (fun x hx => congrArg f (inc_of _ _ (Nat.succ_lt_succ (rg_lt n x hx))))]
    exact ratR.add_comm _ _

/-! ## the shift of the box -/

theorem ss_sh (s : St) (f : St → Q) : ∀ i, ss (fun z => f (nx s z i)) (stG s) = ss f (stG s)
  | 0 => by
    rw [ss_st, ss_st]
    exact rot (fun a => ss (fun b => ss (fun c => ss (fun d => f (a, b, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) (rg s.2.1)) s.1
  | 1 => by
    rw [ss_st, ss_st]
    exact ss_ext _ _ _ (fun a _ => rot (fun b => ss (fun c => ss (fun d => f (a, b, c, d)) (rg s.2.2.2)) (rg s.2.2.1)) s.2.1)
  | 2 => by
    rw [ss_st, ss_st]
    exact ss_ext _ _ _ (fun a _ => ss_ext _ _ _ (fun b _ => rot (fun c => ss (fun d => f (a, b, c, d)) (rg s.2.2.2)) s.2.2.1))
  | _ + 3 => by
    rw [ss_st, ss_st]
    exact ss_ext _ _ _ (fun a _ => ss_ext _ _ _ (fun b _ => ss_ext _ _ _ (fun c _ => rot (fun d => f (a, b, c, d)) s.2.2.2)))

theorem nx_cm (s z : St) (i : Nat) (hi : i < 4) : ∀ μ, μ < 4 → nx s (nx s z μ) i = nx s (nx s z i) μ :=
  lt4 (fun i => ∀ μ, μ < 4 → nx s (nx s z μ) i = nx s (nx s z i) μ) (lt4 _ rfl rfl rfl rfl) (lt4 _ rfl rfl rfl rfl) (lt4 _ rfl rfl rfl rfl) (lt4 _ rfl rfl rfl rfl) i hi

/-- the signs do not change under the shifts -/
def Fl (s : St) (σ : St → Nat × Nat → Q) : Prop := ∀ z p i, σ (nx s z i) p = σ z p

theorem re4_cg {a b c d a' b' c' d' : H4 Q} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') : re4 a b c d = re4 a' b' c' d' := by
  rw [h1, h2, h3, h4]

theorem pt_sh (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (u : St → Nat → H4 Q) (z : St) (p : Nat × Nat) (hp : p ∈ pls) (i : Nat) (hi : i < 4) :
    pt s σ β (fun z μ => u (nx s z i) μ) z p = pt s σ β u (nx s z i) p := by
  unfold pt
  rw [hσ z p i]
  exact congrArg (ratR.mul (ratR.mul β (σ z p))) (re4_cg rfl (congrArg (fun y => u y p.2) (nx_cm s z i hi p.1 (pls_lt p hp).1))
    (congrArg (fun y => u y p.1) (nx_cm s z i hi p.2 (pls_lt p hp).2)) rfl)

/-- **the action does not change under the shift** -/
theorem act_sh (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (u : St → Nat → H4 Q) (i : Nat) (hi : i < 4) :
    Act s σ β (fun z μ => u (nx s z i) μ) = Act s σ β u :=
  (ss_ext _ _ (stG s) (fun z _ => ss_ext _ _ pls (fun p hp => pt_sh s σ hσ β u z p hp i hi))).trans (ss_sh s (fun z => ss (pt s σ β u z) pls) i)

def px (s z : St) : Nat → St
  | 0 => (dc s.1 z.1, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, dc s.2.1 z.2.1, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, dc s.2.2.1 z.2.2.1, z.2.2.2)
  | _ + 3 => (z.1, z.2.1, z.2.2.1, dc s.2.2.2 z.2.2.2)

theorem px_in (s z : St) (h : InS s z) : ∀ i, InS s (px s z i)
  | 0 => ⟨dc_lt _ _ h.1, h.2⟩
  | 1 => ⟨h.1, dc_lt _ _ h.2.1, h.2.2⟩
  | 2 => ⟨h.1, h.2.1, dc_lt _ _ h.2.2.1, h.2.2.2⟩
  | _ + 3 => ⟨h.1, h.2.1, h.2.2.1, dc_lt _ _ h.2.2.2⟩

theorem nx_px (s z : St) (h : InS s z) : ∀ i, nx s (px s z i) i = z
  | 0 => congrArg (fun a => (a, z.2)) (inc_dc _ _ h.1)
  | 1 => congrArg (fun a => (z.1, a, z.2.2)) (inc_dc _ _ h.2.1)
  | 2 => congrArg (fun a => (z.1, z.2.1, a, z.2.2.2)) (inc_dc _ _ h.2.2.1)
  | _ + 3 => congrArg (fun a => (z.1, z.2.1, z.2.2.1, a)) (inc_dc _ _ h.2.2.2)

theorem px_nx (s z : St) (h : InS s z) : ∀ i, px s (nx s z i) i = z
  | 0 => congrArg (fun a => (a, z.2)) (dc_inc _ _ h.1)
  | 1 => congrArg (fun a => (z.1, a, z.2.2)) (dc_inc _ _ h.2.1)
  | 2 => congrArg (fun a => (z.1, z.2.1, a, z.2.2.2)) (dc_inc _ _ h.2.2.1)
  | _ + 3 => congrArg (fun a => (z.1, z.2.1, z.2.2.1, a)) (dc_inc _ _ h.2.2.2)

/-- the links numbered after the shift: (z, μ) has the number of (z + i, μ) -/
def cS (s : St) (i : Nat) : Cod (St × Nat) (fun p => InS s p.1 ∧ p.2 < 4) (nG s) :=
  cmap (C4 s) (fun p => (px s p.1 i, p.2)) (fun p => (nx s p.1 i, p.2)) (fun p h => ⟨px_in s p.1 h.1 i, h.2⟩) (fun p h => ⟨nx_in s p.1 h.1 i, h.2⟩)
    (fun p h => (congrArg (fun a => (a, p.2)) (nx_px s p.1 h.1 i) : (nx s (px s p.1 i) i, p.2) = (p.1, p.2)))
    (fun p h => (congrArg (fun a => (a, p.2)) (px_nx s p.1 h.1 i) : (px s (nx s p.1 i) i, p.2) = (p.1, p.2)))

/-! ## the insertion of one plaquette -/

/-- the plaquette with its sign and the numbers of its links -/
def lk (s : St) (σ : St → Nat × Nat → Q) (z : St) (p : Nat × Nat) : Pq := (σ z p, ix s z p.1, ix s (nx s z p.1) p.2, ix s (nx s z p.2) p.1, ix s z p.2)

/-- the integrand with the plaquettes of the list L inserted -/
def iP (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) (L : List Pq) : MP :=
  mpMul (mpC (ratR.mul (cfQ (od m)) (cN ratR (od m)))) (mpMul (YL 2 ratR.one L) (Eh (YL 2 β (Lg s σ)) (2 * m + 1)))

/-- **the insertion of the plaquette (z, p)** -/
def qp (s : St) (σ : St → Nat × Nat → Q) (β : Q) (z : St) (p : Nat × Nat) : Sq := fun m => integN SU2 haarSU2 (nG s) (iP s σ β m [lk s σ z p])

theorem em (F G : MP) (c : Cf) : evC SU2.N (mpMul F G) c = ratR.mul (evC SU2.N F c) (evC SU2.N G c) := evC_mul SU2 F G c

theorem ec (t : Q) (c : Cf) : evC SU2.N (mpC t) c = t := evP_C _ t

theorem ev_cons (e : Pq) (L : List Pq) (c : Cf) : evC SU2.N (YL 2 ratR.one (e :: L)) c = ratR.add (evC SU2.N (YL 2 ratR.one [e]) c) (evC SU2.N (YL 2 ratR.one L) c) := by
  let X : MP := mpMul (mpC (ratR.mul ratR.one e.1)) (PlaqW.wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
  have h1 : evC SU2.N (YL 2 ratR.one (e :: L)) c = ratR.add (evC SU2.N X c) (evC SU2.N (YL 2 ratR.one L) c) := HaarGenE.evC_add SU2 X (YL 2 ratR.one L) c
  have h2 : evC SU2.N (YL 2 ratR.one [e]) c = ratR.add (evC SU2.N X c) (evC SU2.N (mpC ratR.zero) c) := HaarGenE.evC_add SU2 X (mpC ratR.zero) c
  rw [h1, h2, ec]
  generalize evC SU2.N X c = x
  lib_ring

theorem sum_ins (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : ∀ L : List Pq,
    integN SU2 haarSU2 (nG s) (iP s σ β m L) = ss (fun e => integN SU2 haarSU2 (nG s) (iP s σ β m [e])) L
  | [] => by
    refine Eq.trans (int_eq (nG s) _ (mpC ratR.zero) (fun c _ _ => ?_)) (HaarE.I_const ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)) ratR.zero)
    unfold iP
    rw [em, em, ec, ec]
    show ratR.mul _ (ratR.mul (evC SU2.N (mpC ratR.zero) c) _) = ratR.zero
    rw [ec]
    lib_ring
  | e :: L => by
    have ia : ∀ X Y : MP, integN SU2 haarSU2 (nG s) (mpAdd X Y) = ratR.add (integN SU2 haarSU2 (nG s) X) (integN SU2 haarSU2 (nG s) Y) := fun X Y =>
      (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)).I_add X Y
    suffices r : integN SU2 haarSU2 (nG s) (iP s σ β m (e :: L)) = integN SU2 haarSU2 (nG s) (mpAdd (iP s σ β m [e]) (iP s σ β m L)) by
      rw [r, ia, sum_ins s σ β m L]
      rfl
    refine int_eq (nG s) _ _ (fun c _ _ => ?_)
    refine Eq.trans ?_ (HaarGenE.evC_add SU2 (iP s σ β m [e]) (iP s σ β m L) c).symm
    unfold iP
    rw [em, em, em, em, em, em, ec, ev_cons]
    generalize evC SU2.N (YL 2 ratR.one L) c = x
    generalize evC SU2.N (Eh (YL 2 β (Lg s σ)) (2 * m + 1)) c = y
    generalize evC SU2.N (YL 2 ratR.one [e]) c = w
    generalize ratR.mul (cfQ (od m)) (cN ratR (od m)) = k
    lib_ring

/-- **the insertion of the action is the sum over the plaquettes** -/
theorem mn_sum (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : mn s σ β m = ss (fun z => ss (fun p => qp s σ β z p m) pls) (stG s) := by
  refine Eq.trans (sum_ins s σ β m (Lg s σ)) ?_
  unfold Lg
  rw [ss_fm]
  refine ss_ext _ _ _ (fun z _ => ?_)
  rw [ss_fm]
  exact ss_ext _ _ _ (fun p _ => ss_one _ _)

/-- the integrand as a function of the link variables -/
theorem iP_val (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (iP s σ β m [lk s σ z p]) c = ratR.mul (ratR.mul (cfQ (od m)) (cN ratR (od m)))
      (ratR.mul (pt s σ ratR.one (fun z μ => lq c (ix s z μ)) z p) (PolyJensen.E ratR (Act s σ β (fun z μ => lq c (ix s z μ))) (2 * m + 1))) := by
  unfold iP
  rw [em, em, ec, zg_val s σ β _ c hc uc]
  have b := pls_lt p hp
  have v : evC SU2.N (YL 2 ratR.one [lk s σ z p]) c = ss (tm ratR.one (lq c)) [lk s σ z p] := yl_val ratR.one c uc _ (fun e he => by
    rw [hc]
    cases he with
    | head => exact ⟨ix_lt s _ _ hz b.1, ix_lt s _ _ (nx_in s z hz _) b.2, ix_lt s _ _ (nx_in s z hz _) b.1, ix_lt s _ _ hz b.2⟩
    | tail _ h' => exact nomatch h')
  rw [v, ss_one]
  rfl

/-- **the shift** -/
theorem q_shift (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (i : Nat) (hi : i < 4) (m : Nat) :
    qp s σ β (nx s z i) p m = qp s σ β z p m := by
  refine int_recode (C4 s) (cS s i) _ _ (fun c c' hc hc' uc uc' h => ?_)
  rw [iP_val s σ β m _ (nx_in s z hz i) p hp c hc uc, iP_val s σ β m z hz p hp c' hc' uc']
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix s (nx s y i) μ) := fun y μ hy hμ =>
    lq_eq c c' _ _ (by
      rw [hc]
      exact ix_lt s _ _ (nx_in s y hy i) hμ) (by
      rw [hc']
      exact ix_lt s _ _ hy hμ) (h (y, μ) ⟨hy, hμ⟩).symm
  have b := pls_lt p hp
  have a1 : Act s σ β (fun z μ => lq c' (ix s z μ)) = Act s σ β (fun z μ => lq c (ix s z μ)) :=
    (act_ext s σ β _ (fun y μ => lq c (ix s (nx s y i) μ)) e).trans (act_sh s σ hσ β (fun z μ => lq c (ix s z μ)) i hi)
  have a2 : pt s σ ratR.one (fun z μ => lq c' (ix s z μ)) z p = pt s σ ratR.one (fun z μ => lq c (ix s z μ)) (nx s z i) p := by
    refine Eq.trans ?_ (pt_sh s σ hσ ratR.one (fun z μ => lq c (ix s z μ)) z p hp i hi)
    exact congrArg (ratR.mul (ratR.mul ratR.one (σ z p))) (re4_cg (e z p.1 hz b.1) (e _ p.2 (nx_in s z hz p.1) b.2) (e _ p.1 (nx_in s z hz p.2) b.1) (e z p.2 hz b.2))
  rw [a1, a2]

/-- **every plaquette of a plane has the same insertion** -/
theorem q_zero (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (p : Nat × Nat) (hp : p ∈ pls) (m : Nat) (z : St) (hz : InS s z) :
    qp s σ β z p m = qp s σ β (0, 0, 0, 0) p m := by
  obtain ⟨a, b, c, d⟩ := z
  obtain ⟨ha, hb, hc, hd⟩ := hz
  have z1 : 0 < s.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have z2 : 0 < s.2.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have z3 : 0 < s.2.2.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have t1 : ∀ a, a < s.1 → qp s σ β (a, b, c, d) p m = qp s σ β (0, b, c, d) p m := fun a => by
    induction a with
    | zero => exact fun _ => rfl
    | succ a ih =>
      intro h
      have k := q_shift s σ hσ β (a, b, c, d) ⟨Nat.lt_of_succ_lt h, hb, hc, hd⟩ p hp 0 (by decide) m
      rw [show nx s (a, b, c, d) 0 = (a + 1, b, c, d) from congrArg (fun x => (x, b, c, d)) (inc_of s.1 a h)] at k
      exact k.trans (ih (Nat.lt_of_succ_lt h))
  have t2 : ∀ b, b < s.2.1 → qp s σ β (0, b, c, d) p m = qp s σ β (0, 0, c, d) p m := fun b => by
    induction b with
    | zero => exact fun _ => rfl
    | succ b ih =>
      intro h
      have k := q_shift s σ hσ β (0, b, c, d) ⟨z1, Nat.lt_of_succ_lt h, hc, hd⟩ p hp 1 (by decide) m
      rw [show nx s (0, b, c, d) 1 = (0, b + 1, c, d) from congrArg (fun x => (0, x, c, d)) (inc_of s.2.1 b h)] at k
      exact k.trans (ih (Nat.lt_of_succ_lt h))
  have t3 : ∀ c, c < s.2.2.1 → qp s σ β (0, 0, c, d) p m = qp s σ β (0, 0, 0, d) p m := fun c => by
    induction c with
    | zero => exact fun _ => rfl
    | succ c ih =>
      intro h
      have k := q_shift s σ hσ β (0, 0, c, d) ⟨z1, z2, Nat.lt_of_succ_lt h, hd⟩ p hp 2 (by decide) m
      rw [show nx s (0, 0, c, d) 2 = (0, 0, c + 1, d) from congrArg (fun x => (0, 0, x, d)) (inc_of s.2.2.1 c h)] at k
      exact k.trans (ih (Nat.lt_of_succ_lt h))
  have t4 : ∀ d, d < s.2.2.2 → qp s σ β (0, 0, 0, d) p m = qp s σ β (0, 0, 0, 0) p m := fun d => by
    induction d with
    | zero => exact fun _ => rfl
    | succ d ih =>
      intro h
      have k := q_shift s σ hσ β (0, 0, 0, d) ⟨z1, z2, z3, Nat.lt_of_succ_lt h⟩ p hp 3 (by decide) m
      rw [show nx s (0, 0, 0, d) 3 = (0, 0, 0, d + 1) from congrArg (fun x => (0, 0, 0, x)) (inc_of s.2.2.2 d h)] at k
      exact k.trans (ih (Nat.lt_of_succ_lt h))
  exact (t1 a ha).trans ((t2 b hb).trans ((t3 c hc).trans (t4 d hd)))

/-- the sum of the insertions at the origin over the six planes -/
def q6 (s : St) (σ : St → Nat × Nat → Q) (β : Q) : Sq := fun m => ss (fun p => qp s σ β (0, 0, 0, 0) p m) pls

/-- **the volume times the six insertions** -/
theorem mn_vol (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (m : Nat) : mn s σ β m = ratR.mul (cN ratR (stG s).length) (q6 s σ β m) := by
  rw [mn_sum, ← StartMean.ss_len]
  exact ss_ext _ _ _ (fun z hz => ss_ext _ _ _ (fun p hp => q_zero s σ hσ β p hp m z (stG_in s z hz)))

theorem fl0 (s : St) : Fl s (sg F0) := fun _ _ _ => rfl

/-! ## the number of sites -/

theorem len_fm {A B : Type} (h : A → List B) (n : Nat) (e : ∀ a, (h a).length = n) : ∀ l : List A, (fm h l).length = l.length * n
  | [] => (Nat.zero_mul n).symm
  | a :: l => by
    show (h a ++ fm h l).length = (l.length + 1) * n
    rw [LinkSign.len_app, e a, len_fm h n e l]
    lib_nat

theorem len_rg : ∀ n, (rg n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rg n)

theorem len_st (s : St) : (stG s).length = s.1 * (s.2.1 * (s.2.2.1 * (s.2.2.2 * 1))) := by
  unfold stG
  rw [len_fm _ (s.2.1 * (s.2.2.1 * (s.2.2.2 * 1))) (fun a => ?_), len_rg]
  rw [len_fm _ (s.2.2.1 * (s.2.2.2 * 1)) (fun b => ?_), len_rg]
  rw [len_fm _ (s.2.2.2 * 1) (fun c => ?_), len_rg]
  rw [len_fm _ 1 (fun d => rfl), len_rg]

theorem len_fq (k : Nat) : (stG (fq k)).length = (stG (hq k)).length + (stG (hq k)).length := by
  rw [len_st, len_st]
  show 2 ^ (k + 1) * 2 * _ = 2 ^ (k + 1) * _ + 2 ^ (k + 1) * _
  generalize 2 ^ (k + 1) = a
  show a * 2 * (2 ^ (k + 2) * (2 ^ (k + 2) * (2 ^ (k + 2) * 1))) = a * (2 ^ (k + 2) * (2 ^ (k + 2) * (2 ^ (k + 2) * 1))) + a * (2 ^ (k + 2) * (2 ^ (k + 2) * (2 ^ (k + 2) * 1)))
  generalize 2 ^ (k + 2) * (2 ^ (k + 2) * (2 ^ (k + 2) * 1)) = b
  lib_nat

/-! ## the condition for each plane -/

theorem le_ss {A : Type} (f g : A → Sq) : ∀ L : List A, (∀ a, a ∈ L → Le (f a) (g a)) → Le (fun m => ss (fun a => f a m) L) (fun m => ss (fun a => g a m) L)
  | [], _ => le_ref _
  | a :: L, h => le_add _ _ _ _ (h a (List.Mem.head _)) (le_ss f g L (fun b hb => h b (List.Mem.tail _ hb)))

theorem ss_mul {A : Type} (t : Q) (f : A → Q) : ∀ L : List A, ss (fun a => ratR.mul t (f a)) L = ratR.mul t (ss f L)
  | [] => by
    show ratR.zero = ratR.mul t ratR.zero
    lib_ring
  | a :: L => by
    show ratR.add (ratR.mul t (f a)) (ss (fun a => ratR.mul t (f a)) L) = ratR.mul t (ratR.add (f a) (ss f L))
    rw [ss_mul t f L]
    lib_ring

/-- the insertions of the plaquette (0, p) in the half and the full box -/
abbrev Qh (k : Nat) (g : Q) (p : Nat × Nat) : Sq := qp (hq k) (sg F0) (b2 g) (0, 0, 0, 0) p
abbrev Qf (k : Nat) (g : Q) (p : Nat × Nat) : Sq := qp (fq k) (sg F0) (b2 g) (0, 0, 0, 0) p

/-- **the comparison of one plaquette in the half and the full box** -/
def Pc (k : Nat) (g g' u d : Q) : Prop := ∀ p, p ∈ pls →
  Le (fun m => ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)) (fun m => ratR.add (ratR.mul u (Qf k g' p m)) (ratR.mul d (PF (fq k) F0 (b2 g) m)))

/-- six times the number of sites -/
def vol (k : Nat) : Q := ratR.mul (cN ratR (stG (fq k)).length) (cN ratR 6)

theorem md_plaq (k : Nat) (g g' u d : Q) (h : Pc k g g' u d) : Md k g g' u (ratR.mul (vol k) d) := by
  have a := cm_le (cN ratR (stG (fq k)).length) (B2Box.cN_nn ratR ratO one_nn _) _ _ (le_ss _ _ pls h)
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a
  · show ratR.mul (cN ratR (stG (fq k)).length) (ss (fun p => ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)) pls) =
      ratR.mul (ratR.add (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) (mn (hq k) (sg F0) (b2 g) m)
    rw [ss_mul, mn_vol _ _ (fl0 _), len_fq, SU2Char.cN_add]
    show ratR.mul _ (ratR.mul _ (q6 (hq k) (sg F0) (b2 g) m)) = _
    generalize q6 (hq k) (sg F0) (b2 g) m = q
    generalize PF (hq k) F0 (b2 g) m = z
    generalize cN ratR (stG (hq k)).length = v
    lib_ring
  · show ratR.mul (cN ratR (stG (fq k)).length) (ss (fun p => ratR.add (ratR.mul u (Qf k g' p m)) (ratR.mul d (PF (fq k) F0 (b2 g) m))) pls) =
      ratR.add (ratR.mul u (mn (fq k) (sg F0) (b2 g') m)) (ratR.mul (ratR.mul (vol k) d) (PF (fq k) F0 (b2 g) m))
    rw [ss_add, ss_mul, StartMean.ss_len, mn_vol _ _ (fl0 _)]
    show ratR.mul _ (ratR.add (ratR.mul u (q6 (fq k) (sg F0) (b2 g') m)) (ratR.mul (cN ratR 6) _)) = ratR.add _ (ratR.mul (ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR 6)) d) _)
    generalize q6 (fq k) (sg F0) (b2 g') m = q
    generalize PF (fq k) F0 (b2 g) m = z
    generalize cN ratR (stG (fq k)).length = v
    generalize cN ratR 6 = n
    lib_ring

/-- **one plaquette in the half and the full box (open)** -/
def PlaqClose : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (C : Q) (K : Nat), ratO.le ratR.zero C ∧ ∀ k, K ≤ k → ∃ a, Pos ratR ratO a ∧
  ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
    ∀ u, ratO.le (l 10100) u → ratO.le u (l 10170) → Ls g' k u → ∃ d, ratO.le (ratR.mul (vol k) d) (ratR.mul C (cN ratR (k + 1))) ∧ Pc k g g' u d

/-- **PlaqClose gives MeanGap** -/
theorem mean_plaq (P : PlaqClose) : MeanGap := fun G hG => by
  obtain ⟨C, K, C0, S⟩ := P G hG
  refine ⟨C, K, C0, fun k hk => ?_⟩
  obtain ⟨a, ha, s⟩ := S k hk
  refine ⟨a, ha, fun g g' hg hg' hl h1 h2 u v1 v2 f => ?_⟩
  obtain ⟨d, hd, h⟩ := s g g' hg hg' hl h1 h2 u v1 v2 f
  refine le_tran _ _ _ (md_plaq k g g' u d h) (le_of _ _ (fun m => ratO.add_le_add _ _ _ _ (ratO.le_refl _) ?_))
  have q := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hd) ((pf_nb _ (fq_big k) F0 (b2 g) (b2_nn g hg)).nn m)
  refine UVRec.of_cert ratR ratO _ _ _ q ?_
  generalize PF (fq k) F0 (b2 g) m = z
  generalize ratR.mul (vol k) d = x
  generalize ratR.mul C (cN ratR (k + 1)) = y
  lib_ring

theorem one_plaq (P : PlaqClose) : OneCell := BetaTan.one_mean (mean_plaq P)

end PlaqMean

#print axioms PlaqMean.inc_dc
#print axioms PlaqMean.dc_inc
#print axioms PlaqMean.rot
#print axioms PlaqMean.ss_sh
#print axioms PlaqMean.act_sh
#print axioms PlaqMean.sum_ins
#print axioms PlaqMean.mn_sum
#print axioms PlaqMean.q_shift
#print axioms PlaqMean.q_zero
#print axioms PlaqMean.mn_vol
#print axioms PlaqMean.len_st
#print axioms PlaqMean.md_plaq
#print axioms PlaqMean.mean_plaq
#print axioms PlaqMean.one_plaq
