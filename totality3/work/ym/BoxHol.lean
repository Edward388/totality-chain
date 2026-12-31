/-
  ym/BoxHol — T45, CL1-b3 (Band0, region of BandP, step 47m-15cp): **a configuration of the box with links 1 on the tree and small action is near the base given by four holonomies, and these nearly commute**.
    it Rg    the points of a ring as the iterates of the shift, and their numbers
    st       the site with four natural coordinates; per: the shifts by the sides do nothing
    small    every plaquette has defect at most the action
    cl       cl d z a b is a at the links which close the direction d and b at the others; tB_cl: the twists of the box have this form
    near     **|Y(d, z) (H_d at the closing links, 1 at the others)* − 1|² ≤ C s and |H_μ H_ν (H_ν H_μ)* − 1|² ≤ C' s**, s the action
  C and C' depend on the box, so this serves boxes with sides at most a small power of β.  The base with one axis is ym/TorBase; the cells are not chosen here.
  BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxTurn
import ym.TorFlat
import ym.TimeNum

namespace BoxHol

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingShift TreeAll
open NumSys (Nm' nj)
open TorCurl (tt n2 pm)
open GaussSum (sm)
open BoxPlq (PL D6 lb lp lx q1)
open BoxAt (ns rs rn rr cn cr nB tB' u1)
open FreeLnk (Bx Tz)
open CurlMove (plq)
open BoxTurn (df1 Ad)
open TorusComb (sft Uc Pc hol dr)
open SU2Char (cN)

/-- four natural coordinates -/
abbrev P4 := TorusComb.Pt

/-! ## one ring -/

/-- the iterates of the shift -/
def it (j : Nat) : Nat → HalfOb.Pt j
  | 0 => p0 j
  | n + 1 => ns j (it j n)

/-- the ring with N + 1 points numbered along the shift -/
structure Rg (j N : Nat) (q : HalfOb.Pt j → Nat) : Prop where
  le : ∀ x, q x ≤ N
  bk : ∀ x, it j (q x) = x
  fw : ∀ t, t ≤ N → q (it j t) = t
  cy : it j (N + 1) = p0 j
  sm : ∀ x y, sc j x = some y → q x < N
  nn : ∀ x, sc j x = none → q x = N

theorem rg (j : Nat) : ∃ N q, N + 1 = nj j 1 ∧ Rg j N q := by
  obtain ⟨N, τ, τ', e, a, b, c, d⟩ := TimeNum.ring_t j
  have k : ∀ t, t ≤ N → it j t = τ t := fun t => by
    induction t with
    | zero => exact fun _ => b.symm
    | succ t ih =>
      intro h
      show ns j (it j t) = _
      rw [ih (Nat.le_of_succ_le h)]
      unfold ns
      rw [d t h]
      rfl
  have le : ∀ x, τ' x ≤ N := fun x => Nat.le_of_lt_succ (a.1 x)
  refine ⟨N, τ', e, le, fun x => (k _ (le x)).trans (a.2.1 x), fun t h => ?_, ?_, fun x y h => ?_, fun x h => ?_⟩
  · rw [k t h]
    exact a.2.2.1 t (Nat.lt_succ_of_le h)
  · show ns j (it j N) = _
    rw [k N (Nat.le_refl _), c]
    unfold ns
    rw [sc_p1]
    rfl
  · cases Nat.lt_or_ge (τ' x) N with
    | inl g => exact g
    | inr g =>
      have q := a.2.1 x
      rw [Nat.le_antisymm (le x) g, c] at q
      rw [← q, sc_p1] at h
      exact Option.noConfusion rfl (heq_of_eq h)
  · cases Nat.lt_or_ge (τ' x) N with
    | inr g => exact Nat.le_antisymm (le x) g
    | inl g =>
      have q := d _ g
      rw [a.2.1 x, h] at q
      exact Option.noConfusion rfl (heq_of_eq q)

theorem it_per (j N : Nat) (q : HalfOb.Pt j → Nat) (r : Rg j N q) : ∀ t, it j (t + (N + 1)) = it j t
  | 0 => by
    rw [Nat.zero_add]
    exact r.cy
  | t + 1 => by
    rw [Nat.succ_add]
    exact congrArg (ns j) (it_per j N q r t)

/-! ## the sites -/

section
variable (i j : Nat)

/-- the site with four coordinates -/
def st (z : P4) : Bx i j := (it i z.1, (it j z.2.1, (it j z.2.2.1, it j z.2.2.2)))

/-- the sides -/
def ln (N M : Nat) : Nat → Nat
  | 0 => N + 1
  | _ + 1 => M + 1

/-- cl d z a b is a at the links which close the direction d and b at the others -/
def cl {A : Type} : Nat → Bx i j → A → A → A
  | 0, z, a, b => el a (fun _ => b) (sc i z.1)
  | 1, z, a, b => el a (fun _ => b) (sc j z.2.1)
  | 2, z, a, b => el a (fun _ => b) (sc j z.2.2.1)
  | 3, z, a, b => el a (fun _ => b) (sc j z.2.2.2)
  | _ + 4, _, _, b => b

/-- four values -/
def v4 {A : Type} (a b c e : A) : Nat → A
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => e

/-- the twists of the box -/
theorem tB_cl (v0 v1 v2 v3 : Q × Q) : ∀ d z, tB' i v0 j v1 v2 v3 d z = cl i j d z (v4 v0 v1 v2 v3 d) u1
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, _ => rfl

theorem cl_or {A : Type} (d : Nat) (z : Bx i j) : (∀ a b : A, cl i j d z a b = a) ∨ (∀ a b : A, cl i j d z a b = b) := by
  match d with
  | 0 =>
    show (∀ a b : A, el a (fun _ => b) (sc i z.1) = a) ∨ (∀ a b : A, el a (fun _ => b) (sc i z.1) = b)
    cases sc i z.1 with
    | none => exact Or.inl (fun _ _ => rfl)
    | some _ => exact Or.inr (fun _ _ => rfl)
  | 1 =>
    show (∀ a b : A, el a (fun _ => b) (sc j z.2.1) = a) ∨ (∀ a b : A, el a (fun _ => b) (sc j z.2.1) = b)
    cases sc j z.2.1 with
    | none => exact Or.inl (fun _ _ => rfl)
    | some _ => exact Or.inr (fun _ _ => rfl)
  | 2 =>
    show (∀ a b : A, el a (fun _ => b) (sc j z.2.2.1) = a) ∨ (∀ a b : A, el a (fun _ => b) (sc j z.2.2.1) = b)
    cases sc j z.2.2.1 with
    | none => exact Or.inl (fun _ _ => rfl)
    | some _ => exact Or.inr (fun _ _ => rfl)
  | 3 =>
    show (∀ a b : A, el a (fun _ => b) (sc j z.2.2.2) = a) ∨ (∀ a b : A, el a (fun _ => b) (sc j z.2.2.2) = b)
    cases sc j z.2.2.2 with
    | none => exact Or.inl (fun _ _ => rfl)
    | some _ => exact Or.inr (fun _ _ => rfl)
  | _ + 4 => exact Or.inr (fun _ _ => rfl)

variable (N M : Nat) (q : HalfOb.Pt i → Nat) (p : HalfOb.Pt j → Nat) (hq : Rg i N q) (hp : Rg j M p)

/-- the coordinates in the box -/
def In (z : P4) : Prop := z.1 ≤ N ∧ z.2.1 ≤ M ∧ z.2.2.1 ≤ M ∧ z.2.2.2 ≤ M
/-- the coordinates of a site -/
def co (x : Bx i j) : P4 := (q x.1, p x.2.1, p x.2.2.1, p x.2.2.2)

include hq hp

theorem co_in (x : Bx i j) : In N M (co i j q p x) := ⟨hq.le _, hp.le _, hp.le _, hp.le _⟩

theorem st_co (x : Bx i j) : st i j (co i j q p x) = x := by
  show (it i (q x.1), (it j (p x.2.1), (it j (p x.2.2.1), it j (p x.2.2.2)))) = x
  rw [hq.bk, hp.bk, hp.bk, hp.bk]

theorem co_st (z : P4) (h : In N M z) : co i j q p (st i j z) = z := by
  show (q (it i z.1), p (it j z.2.1), p (it j z.2.2.1), p (it j z.2.2.2)) = z
  rw [hq.fw _ h.1, hp.fw _ h.2.1, hp.fw _ h.2.2.1, hp.fw _ h.2.2.2]

theorem st_per (z : P4) : ∀ d, st i j (sft (ln N M d) z d) = st i j z
  | 0 => congrArg (fun t => (t, (it j z.2.1, (it j z.2.2.1, it j z.2.2.2)))) (it_per i N q hq z.1)
  | 1 => congrArg (fun t => (it i z.1, (t, (it j z.2.2.1, it j z.2.2.2)))) (it_per j M p hp z.2.1)
  | 2 => congrArg (fun t => (it i z.1, (it j z.2.1, (t, it j z.2.2.2)))) (it_per j M p hp z.2.2.1)
  | _ + 3 => congrArg (fun t => (it i z.1, (it j z.2.1, (it j z.2.2.1, t)))) (it_per j M p hp z.2.2.2)

/-- a step which does not close stays in the box -/
theorem step_in (x : Bx i j) : ∀ d, d < 4 → (∀ a b : Bool, cl i j d x a b = b) → In N M (sft 1 (co i j q p x) d) := fun d hd h => by
  have key : ∀ (j M : Nat) (p : HalfOb.Pt j → Nat) (_ : Rg j M p) (y : HalfOb.Pt j), (∀ a b : Bool, el a (fun _ => b) (sc j y) = b) → p y + 1 ≤ M := fun j M p r y h => by
    cases e : sc j y with
    | none =>
      rw [e] at h
      exact Bool.noConfusion (show true = false from h true false)
    | some u => exact r.sm y u e
  match d with
  | 0 => exact ⟨key i N q hq x.1 h, hp.le _, hp.le _, hp.le _⟩
  | 1 => exact ⟨hq.le _, key j M p hp x.2.1 h, hp.le _, hp.le _⟩
  | 2 => exact ⟨hq.le _, hp.le _, key j M p hp x.2.2.1 h, hp.le _⟩
  | 3 => exact ⟨hq.le _, hp.le _, hp.le _, key j M p hp x.2.2.2 h⟩
  | _ + 4 => exact absurd hd (Nat.not_lt_of_ge (Nat.le_add_left _ _))

/-- a step which closes comes from the other side -/
theorem step_out (x : Bx i j) : ∀ d, d < 4 → (∀ a b : Bool, cl i j d x a b = a) → ∃ w, In N M w ∧ sft 1 (co i j q p x) d = sft (ln N M d) w d := fun d hd h => by
  have key : ∀ (j M : Nat) (p : HalfOb.Pt j → Nat) (_ : Rg j M p) (y : HalfOb.Pt j), (∀ a b : Bool, el a (fun _ => b) (sc j y) = a) → p y + 1 = 0 + (M + 1) := fun j M p r y h => by
    cases e : sc j y with
    | none => rw [r.nn y e, Nat.zero_add]
    | some u =>
      rw [e] at h
      exact Bool.noConfusion (show false = true from h true false)
  match d with
  | 0 => exact ⟨(0, p x.2.1, p x.2.2.1, p x.2.2.2), ⟨Nat.zero_le _, hp.le _, hp.le _, hp.le _⟩, congrArg (fun t => (t, p x.2.1, p x.2.2.1, p x.2.2.2)) (key i N q hq x.1 h)⟩
  | 1 => exact ⟨(q x.1, 0, p x.2.2.1, p x.2.2.2), ⟨hq.le _, Nat.zero_le _, hp.le _, hp.le _⟩, congrArg (fun t => (q x.1, t, p x.2.2.1, p x.2.2.2)) (key j M p hp x.2.1 h)⟩
  | 2 => exact ⟨(q x.1, p x.2.1, 0, p x.2.2.2), ⟨hq.le _, hp.le _, Nat.zero_le _, hp.le _⟩, congrArg (fun t => (q x.1, p x.2.1, t, p x.2.2.2)) (key j M p hp x.2.2.1 h)⟩
  | 3 => exact ⟨(q x.1, p x.2.1, p x.2.2.1, 0), ⟨hq.le _, hp.le _, hp.le _, Nat.zero_le _⟩, congrArg (fun t => (q x.1, p x.2.1, p x.2.2.1, t)) (key j M p hp x.2.2.2 h)⟩
  | _ + 4 => exact absurd hd (Nat.not_lt_of_ge (Nat.le_add_left _ _))

end

/-! ## the plaquettes -/

theorem df_w (P : H4 Q) (h : qn ratR P = ratR.one) : df ratR P = ratR.add (ratR.add ratR.one (ratR.neg P.w)) (ratR.add ratR.one (ratR.neg P.w)) := CurlMove.qn_m1 ratR P h

theorem df0 (P : H4 Q) : ratO.le ratR.zero (df ratR P) := qn0 ratR ratO _

theorem sm_in {A : Type} (f : A → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ (l : List A) (a : A), a ∈ l → ratO.le (f a) (sm ratR f l)
  | [], _, k => nomatch k
  | b :: l, a, k => by
    have s0 : ratO.le ratR.zero (sm ratR f l) := GaussSum.sm_nn ratR ratO f l (fun a _ => h a)
    cases k with
    | head => exact of_cert ratR ratO _ _ _ s0 (by
        show ratR.add (ratR.add (f _) (sm ratR f l)) (ratR.neg (f _)) = _
        generalize sm ratR f l = x
        generalize f _ = y
        lib_ring)
    | tail _ k => exact ratO.le_trans _ _ _ (sm_in f h l a k) (of_cert ratR ratO _ _ _ (h b) (by
        show ratR.add (ratR.add (f b) (sm ratR f l)) (ratR.neg (sm ratR f l)) = _
        generalize sm ratR f l = x
        generalize f b = y
        lib_ring))

theorem in_map {A B : Type} (f : A → B) : ∀ (l : List A) (a : A), a ∈ l → f a ∈ l.map f
  | [], _, k => nomatch k
  | b :: l, a, k => by
    cases k with
    | head => exact List.Mem.head _
    | tail _ k => exact List.Mem.tail _ (in_map f l a k)

theorem in_l {A : Type} (l' : List A) : ∀ (l : List A) (a : A), a ∈ l → a ∈ l ++ l'
  | [], _, k => nomatch k
  | b :: l, a, k => by
    cases k with
    | head => exact List.Mem.head _
    | tail _ k => exact List.Mem.tail _ (in_l l' l a k)

theorem in_r {A : Type} (l' : List A) (a : A) (k : a ∈ l') : ∀ l : List A, a ∈ l ++ l'
  | [] => k
  | _ :: l => List.Mem.tail _ (in_r l' a k l)

theorem in_lp : ∀ (j : Nat) (x : HalfOb.Pt j), x ∈ lp j
  | 0, () => List.Mem.head _
  | j + 1, Sum.inl x => in_l _ _ _ (in_map Sum.inl _ x (in_lp j x))
  | j + 1, Sum.inr x => in_r _ _ (in_map Sum.inr _ x (in_lp j x)) _

theorem in_lx {Y Z : Type} (m : List Z) (z : Z) (hz : z ∈ m) : ∀ (l : List Y) (y : Y), y ∈ l → (y, z) ∈ lx m l
  | [], _, k => nomatch k
  | b :: l, y, k => by
    cases k with
    | head => exact in_l _ _ _ (in_map (fun z => (b, z)) m z hz)
    | tail _ k => exact in_r _ _ (in_lx m z hz l y k) _

theorem in_lb (i j : Nat) (z : Bx i j) : z ∈ lb i j := in_lx _ _ (in_lx _ _ (in_lx _ _ (in_lp j _) _ _ (in_lp j _)) _ _ (in_lp j _)) _ _ (in_lp i _)

theorem in_PL {Z : Type} (nx : Nat → Z → Z) (L : List Z) (z : Z) (hz : z ∈ L) (d : Nat × Nat) : ∀ D : List (Nat × Nat), d ∈ D → q1 nx d z ∈ PL nx L D
  | [], k => nomatch k
  | e :: D, k => by
    cases k with
    | head => exact in_l _ _ _ (in_map (q1 nx d) L z hz)
    | tail _ k => exact in_r _ _ (in_PL nx L z hz d D k) _

theorem plq_un {A : Type} (Y : A → H4 Q) (u : ∀ a, qn ratR (Y a) = ratR.one) (p : A × A × A × A) : qn ratR (plq ratR Y p) = ratR.one :=
  RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (RectStokes.un_mul ratR _ _ (u _) (u _)) ((RectStokes.qn_qc ratR _).trans (u _))) ((RectStokes.qn_qc ratR _).trans (u _))

/-- the same plaquette read backwards -/
theorem pl_b (a b c d : H4 Q) : df ratR (CombGauge.pl ratR a b c d) = df ratR (qm ratR (qm ratR (qm ratR b d) (qc ratR c)) (qc ratR a)) := by
  rw [← TorusComb.df_qc]
  unfold CombGauge.pl
  rw [RectStokes.qc_qm, TorusComb.qcc, RectStokes.qc_qm, ← RectStokes.qm_assoc]

section
variable {i j : Nat} (Y : Nat × Bx i j → H4 Q) (u : ∀ a, qn ratR (Y a) = ratR.one)

/-- the configuration in natural coordinates -/
def Ux (a b c e μ : Nat) : H4 Q := Y (μ, st i j (a, b, c, e))

include u in
theorem small (z : Bx i j) (d : Nat × Nat) (hd : d ∈ D6) : ratO.le (df ratR (plq ratR Y (q1 (nB i j) d z))) (Ad i j Y) := by
  rw [df_w _ (plq_un Y u _)]
  exact sm_in (df1 Y) (fun q => by
    have a := df0 (plq ratR Y q)
    rw [df_w _ (plq_un Y u q)] at a
    exact a) _ _ (in_PL (nB i j) (lb i j) z (in_lb i j z) d D6 hd)

variable (s : Q) (hs : ratO.le (Ad i j Y) s)

include u hs in
theorem ux_sm : TorusComb.Sm ratR ratO s (Ux Y) := by
  have k : ∀ (z : Bx i j) (d : Nat × Nat), d ∈ D6 → ratO.le (df ratR (plq ratR Y (q1 (nB i j) d z))) s := fun z d hd => ratO.le_trans _ _ _ (small Y u z d hd) hs
  refine ⟨fun a b c e => ?_, fun a b c e => ?_, fun a b c e => ?_, fun a b c => ?_, fun a b c => ?_, fun a b => ?_⟩
  · have h := k (st i j (a, b, c, e)) (2, 3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    unfold CombGauge.d32
    rw [pl_b]
    exact h
  · have h := k (st i j (a, b, c, e)) (1, 3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    unfold CombGauge.d31
    rw [pl_b]
    exact h
  · have h := k (st i j (a, b, c, e)) (0, 3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    unfold CombGauge.d30
    rw [pl_b]
    exact h
  · have h := k (st i j (a, b, c, 0)) (1, 2) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    unfold CombGauge.d21
    rw [pl_b]
    exact h
  · have h := k (st i j (a, b, c, 0)) (0, 2) (List.Mem.tail _ (List.Mem.head _))
    unfold CombGauge.d20
    rw [pl_b]
    exact h
  · have h := k (st i j (a, b, 0, 0)) (0, 1) (List.Mem.head _)
    unfold CombGauge.d10
    rw [pl_b]
    exact h

/-! ## the tree -/

variable (T : Trs i j) (hT : ∀ d z, Tz T d z → Y (d, z) = qo ratR)
variable (N M : Nat) (q : HalfOb.Pt i → Nat) (p : HalfOb.Pt j → Nat) (hq : Rg i N q) (hp : Rg j M p)

/-- the links of the tree do not close -/
theorem open_l (k : Nat) (hk : k < T.v) : ∀ a b : Bool, cl i j (T.g k).1 (T.κ (T.g k).2) a b = b := by
  obtain ⟨_, _, _, h⟩ := T.hg k hk
  cases cl_or i j (A := Q × Q) (T.g k).1 (T.κ (T.g k).2) with
  | inl g =>
    have w := h ((ratR.zero, ratR.zero), (ratR.zero, ratR.zero), (ratR.zero, ratR.zero), (ratR.zero, ratR.zero))
    rw [show tB' i (ratR.zero, ratR.zero) j (ratR.zero, ratR.zero) (ratR.zero, ratR.zero) (ratR.zero, ratR.zero) (T.g k).1 (T.κ (T.g k).2) = _ from tB_cl i j _ _ _ _ _ _, g] at w
    have z : ∀ d, (v4 (ratR.zero, ratR.zero) (ratR.zero, ratR.zero) (ratR.zero, ratR.zero) (ratR.zero, ratR.zero) d : Q × Q) = (ratR.zero, ratR.zero) := fun d => by
      match d with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
    rw [z] at w
    exact absurd (congrArg Prod.fst w).symm HaarGenS.one_ne
  | inr g =>
    generalize (T.g k).1 = d at g
    generalize T.κ (T.g k).2 = z at g
    intro a b
    cases cl_or i j (A := Bool) d z with
    | inr f => exact f a b
    | inl f =>
      exfalso
      have e : ∀ c : Bool, cl i j d z ratR.one (ratR.zero : Q) = (match cl i j d z true false with | true => ratR.one | false => ratR.zero) := fun _ => by
        match d with
        | 0 =>
          show el _ _ (sc i z.1) = (match el true (fun _ => false) (sc i z.1) with | true => ratR.one | false => ratR.zero)
          cases sc i z.1 <;> rfl
        | 1 =>
          show el _ _ (sc j z.2.1) = (match el true (fun _ => false) (sc j z.2.1) with | true => ratR.one | false => ratR.zero)
          cases sc j z.2.1 <;> rfl
        | 2 =>
          show el _ _ (sc j z.2.2.1) = (match el true (fun _ => false) (sc j z.2.2.1) with | true => ratR.one | false => ratR.zero)
          cases sc j z.2.2.1 <;> rfl
        | 3 =>
          show el _ _ (sc j z.2.2.2) = (match el true (fun _ => false) (sc j z.2.2.2) with | true => ratR.one | false => ratR.zero)
          cases sc j z.2.2.2 <;> rfl
        | _ + 4 => rfl
      have e2 : cl i j d z (ratR.one, ratR.one) (ratR.zero, ratR.zero) = ((cl i j d z ratR.one ratR.zero, cl i j d z ratR.one ratR.zero) : Q × Q) := by
        match d with
        | 0 =>
          show el _ _ (sc i z.1) = (el _ _ (sc i z.1), el _ _ (sc i z.1))
          cases sc i z.1 <;> rfl
        | 1 =>
          show el _ _ (sc j z.2.1) = (el _ _ (sc j z.2.1), el _ _ (sc j z.2.1))
          cases sc j z.2.1 <;> rfl
        | 2 =>
          show el _ _ (sc j z.2.2.1) = (el _ _ (sc j z.2.2.1), el _ _ (sc j z.2.2.1))
          cases sc j z.2.2.1 <;> rfl
        | 3 =>
          show el _ _ (sc j z.2.2.2) = (el _ _ (sc j z.2.2.2), el _ _ (sc j z.2.2.2))
          cases sc j z.2.2.2 <;> rfl
        | _ + 4 => rfl
      rw [g, e true, f] at e2
      exact HaarGenS.one_ne (congrArg Prod.fst e2).symm

/-- a step of the site is a step of the coordinates -/
theorem st_s (z : P4) : ∀ d, d < 4 → st i j (sft 1 z d) = nB i j d (st i j z)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem dr_l : ∀ d, d < 4 → dr d = d
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

include hq hp in
/-- every site has a parent or is the origin -/
theorem par (z : P4) (h : In N M z) : z = (0, 0, 0, 0) ∨ ∃ k, k < T.v ∧ T.κ' (st i j z) = k + 1 ∧ In N M (co i j q p (T.κ (T.g k).2)) ∧ T.κ' (st i j (co i j q p (T.κ (T.g k).2))) < T.κ' (st i j z) ∧
    sft 1 (co i j q p (T.κ (T.g k).2)) (T.g k).1 = z ∧ st i j (co i j q p (T.κ (T.g k).2)) = T.κ (T.g k).2 := by
  have step : ∀ z, In N M z → ∀ k, T.κ' (st i j z) = k + 1 → k < T.v ∧ T.κ' (st i j z) = k + 1 ∧ In N M (co i j q p (T.κ (T.g k).2)) ∧ T.κ' (st i j (co i j q p (T.κ (T.g k).2))) < T.κ' (st i j z) ∧
      sft 1 (co i j q p (T.κ (T.g k).2)) (T.g k).1 = z ∧ st i j (co i j q p (T.κ (T.g k).2)) = T.κ (T.g k).2 := fun z h k e => by
    have lt := T.hN.1 (st i j z)
    rw [e] at lt
    have hk : k < T.v := Nat.lt_of_succ_lt_succ lt
    obtain ⟨h1, h2, h3, _⟩ := T.hg k hk
    have b := st_co i j N M q p hq hp (T.κ (T.g k).2)
    have o := step_in i j N M q p hq hp _ _ h1 (open_l T k hk)
    refine ⟨hk, e, co_in i j N M q p hq hp _, ?_, ?_, b⟩
    · rw [b, e, T.hN.2.2.1 _ (Nat.lt_of_lt_of_le h2 (Nat.le_succ_of_le hk))]
      exact h2
    · have c := st_s (i := i) (j := j) (co i j q p (T.κ (T.g k).2)) _ h1
      rw [b, h3, ← e, T.hN.2.1] at c
      have c2 := congrArg (co i j q p) c
      rw [co_st i j N M q p hq hp _ o, co_st i j N M q p hq hp _ h] at c2
      exact c2
  have ne : ∀ z d, sft 1 z d ≠ (0, 0, 0, 0) := fun z d e => by
    match d with
    | 0 => exact Nat.noConfusion (congrArg (fun t : P4 => t.1) e)
    | 1 => exact Nat.noConfusion (congrArg (fun t : P4 => t.2.1) e)
    | 2 => exact Nat.noConfusion (congrArg (fun t : P4 => t.2.2.1) e)
    | _ + 3 => exact Nat.noConfusion (congrArg (fun t : P4 => t.2.2.2) e)
  have z0 : In N M (0, 0, 0, 0) := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have r0 : T.κ' (st i j (0, 0, 0, 0)) = 0 := by
    cases e : T.κ' (st i j (0, 0, 0, 0)) with
    | zero => rfl
    | succ k => exact absurd (step _ z0 k e).2.2.2.2.1 (ne _ _)
  cases e : T.κ' (st i j z) with
  | zero =>
    refine Or.inl ?_
    have a := T.hN.2.1 (st i j z)
    have b := T.hN.2.1 (st i j (0, 0, 0, 0))
    rw [e] at a
    rw [r0, a] at b
    have c := congrArg (co i j q p) b
    rw [co_st i j N M q p hq hp _ h, co_st i j N M q p hq hp _ z0] at c
    exact c
  | succ k =>
    have a := step z h k e
    rw [e] at a
    exact Or.inr ⟨k, a⟩

variable (L : Nat) (hN : N + 1 ≤ L) (hM : M + 1 ≤ L)

/-- the four holonomies -/
def Ho (μ : Nat) : H4 Q := TorFlat.Hs ratR (Ux Y) (ln N M) μ (0, 0, 0, 0)

include u in
theorem ho_un (μ : Nat) : qn ratR (Ho Y N M μ) = ratR.one := TorFlat.uH ratR (Ux Y) (fun _ _ _ _ _ => u _) (ln N M) μ _

include u hs hT hq hp hN hM in
/-- **the configuration is near the base of its four holonomies, and these nearly commute** -/
theorem near (s0 : ratO.le ratR.zero s) :
    (∀ d z, d < 4 → ratO.le (df ratR (qm ratR (Y (d, z)) (qc ratR (cl i j d z (Ho Y N M d) (qo ratR))))) (ratR.mul (cN ratR (TorFlat.Nt T.v L * TorFlat.Nt T.v L)) s)) ∧
    ∀ μ ν, ratO.le (df ratR (qm ratR (qm ratR (Ho Y N M μ) (Ho Y N M ν)) (qc ratR (qm ratR (Ho Y N M ν) (Ho Y N M μ))))) (ratR.mul (cN ratR (16 * (L * L) * (16 * (L * L)))) s) := by
  have hl : ∀ μ, ln N M μ ≤ L := fun μ => by
    match μ with
    | 0 => exact hN
    | _ + 1 => exact hM
  have per : ∀ z ρ μ, Uc (Ux Y) (sft (ln N M ρ) z ρ) μ = Uc (Ux Y) z μ := fun z ρ μ => congrArg (fun t => Y (dr μ, t)) (st_per i j N M q p hq hp z ρ)
  have A := TorFlat.flat ratR ratO s (Ux Y) (fun _ _ _ _ _ => u _) (ln N M) L hl per (ux_sm Y u s hs) (In N M)
    (fun z h => ⟨Nat.le_of_succ_le (Nat.le_trans (Nat.succ_le_succ h.1) hN), Nat.le_of_succ_le (Nat.le_trans (Nat.succ_le_succ h.2.1) hM), Nat.le_of_succ_le (Nat.le_trans (Nat.succ_le_succ h.2.2.1) hM), Nat.le_of_succ_le (Nat.le_trans (Nat.succ_le_succ h.2.2.2) hM)⟩)
    (fun z => T.κ' (st i j z)) (fun z h => by
      cases par T N M q p hq hp z h with
      | inl e => exact Or.inl e
      | inr e =>
        obtain ⟨k, hk, _, h1, h2, h3, h4⟩ := e
        refine Or.inr ⟨(T.g k).1, _, h1, h2, h3, ?_⟩
        show Y (dr (T.g k).1, st i j (co i j q p (T.κ (T.g k).2))) = _
        rw [h4, dr_l _ (T.hg k hk).1]
        exact hT _ _ ⟨k, hk, rfl, rfl⟩)
    T.v (fun z _ => Nat.le_of_lt_succ (T.hN.1 _)) RootLow.o1 s0
  obtain ⟨A1, A2, A3⟩ := A
  refine ⟨fun d z hd => ?_, A3⟩
  have e : Uc (Ux Y) (co i j q p z) d = Y (d, z) := by
    show Y (dr d, st i j (co i j q p z)) = _
    rw [st_co i j N M q p hq hp, dr_l d hd]
  have ci := co_in i j N M q p hq hp z
  have two : ∀ a b : H4 Q, ((∀ a b : Bool, cl i j d z a b = a) ∧ cl i j d z a b = a) ∨ ((∀ a b : Bool, cl i j d z a b = b) ∧ cl i j d z a b = b) := fun a b => by
    match d with
    | 0 =>
      show ((∀ a b : Bool, el a (fun _ => b) (sc i z.1) = a) ∧ el a (fun _ => b) (sc i z.1) = a) ∨ ((∀ a b : Bool, el a (fun _ => b) (sc i z.1) = b) ∧ el a (fun _ => b) (sc i z.1) = b)
      cases sc i z.1 with
      | none => exact Or.inl ⟨fun _ _ => rfl, rfl⟩
      | some _ => exact Or.inr ⟨fun _ _ => rfl, rfl⟩
    | 1 =>
      show ((∀ a b : Bool, el a (fun _ => b) (sc j z.2.1) = a) ∧ el a (fun _ => b) (sc j z.2.1) = a) ∨ ((∀ a b : Bool, el a (fun _ => b) (sc j z.2.1) = b) ∧ el a (fun _ => b) (sc j z.2.1) = b)
      cases sc j z.2.1 with
      | none => exact Or.inl ⟨fun _ _ => rfl, rfl⟩
      | some _ => exact Or.inr ⟨fun _ _ => rfl, rfl⟩
    | 2 =>
      show ((∀ a b : Bool, el a (fun _ => b) (sc j z.2.2.1) = a) ∧ el a (fun _ => b) (sc j z.2.2.1) = a) ∨ ((∀ a b : Bool, el a (fun _ => b) (sc j z.2.2.1) = b) ∧ el a (fun _ => b) (sc j z.2.2.1) = b)
      cases sc j z.2.2.1 with
      | none => exact Or.inl ⟨fun _ _ => rfl, rfl⟩
      | some _ => exact Or.inr ⟨fun _ _ => rfl, rfl⟩
    | 3 =>
      show ((∀ a b : Bool, el a (fun _ => b) (sc j z.2.2.2) = a) ∧ el a (fun _ => b) (sc j z.2.2.2) = a) ∨ ((∀ a b : Bool, el a (fun _ => b) (sc j z.2.2.2) = b) ∧ el a (fun _ => b) (sc j z.2.2.2) = b)
      cases sc j z.2.2.2 with
      | none => exact Or.inl ⟨fun _ _ => rfl, rfl⟩
      | some _ => exact Or.inr ⟨fun _ _ => rfl, rfl⟩
    | _ + 4 => exact Or.inr ⟨fun _ _ => rfl, rfl⟩
  cases two (Ho Y N M d) (qo ratR) with
  | inl g =>
    obtain ⟨w, w1, w2⟩ := step_out i j N M q p hq hp z d hd g.1
    have a := A2 _ w d ci w1 w2
    rw [e] at a
    rw [g.2]
    exact a
  | inr g =>
    have a := A1 _ d ci (step_in i j N M q p hq hp z d hd g.1)
    rw [e] at a
    have o : qc ratR (qo ratR) = qo ratR := by
      apply h4_ext <;> (dsimp only [qc, qo, ng]; try lib_ring)
    rw [g.2, o, RectStokes.qm_one]
    exact a

end

end BoxHol
#print axioms BoxHol.rg
#print axioms BoxHol.it_per
#print axioms BoxHol.tB_cl
#print axioms BoxHol.cl_or
#print axioms BoxHol.co_in
#print axioms BoxHol.st_co
#print axioms BoxHol.co_st
#print axioms BoxHol.st_per
#print axioms BoxHol.step_in
#print axioms BoxHol.step_out
#print axioms BoxHol.df_w
#print axioms BoxHol.df0
#print axioms BoxHol.sm_in
#print axioms BoxHol.in_map
#print axioms BoxHol.in_l
#print axioms BoxHol.in_r
#print axioms BoxHol.in_lp
#print axioms BoxHol.in_lx
#print axioms BoxHol.in_lb
#print axioms BoxHol.in_PL
#print axioms BoxHol.plq_un
#print axioms BoxHol.pl_b
#print axioms BoxHol.small
#print axioms BoxHol.ux_sm
#print axioms BoxHol.open_l
#print axioms BoxHol.st_s
#print axioms BoxHol.dr_l
#print axioms BoxHol.par
#print axioms BoxHol.ho_un
#print axioms BoxHol.near
