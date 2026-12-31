/-
  ym/ProdNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15ag): the product over the numbered modes of a slice is the product over the shells of ym/TwShell.
    same     a product over numbered places does not depend on the numbering (from ym/PivPer, by forms which are already diagonal)
    pt_li    the product over the places of a ring in terms of the number ex of a place is the product over the list of the shells
    slice_pr **the product over all modes of a slice, two real modes for each complex one, in any numbering, is the square of
             φ(mass of (0,0,0)) times the product of φ(mass) over the shells**, for every positive φ
  So the bound of ym/NearDir.ratio can be used for the product in ym/BoxPiv.ratio.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingDir
import ym.PivPer

namespace ProdNum

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing
open NumSys (Nm' Nu nj)
open PivAdd PivFun PivMove
open PowTree (ex)
open BoxPiv (pick pick_t pick_f)
open TwShell (sh en2 ms sb sb_eq up)
open BoxModes (tri li)

/-! ## products of numbers -/

theorem pr_ext : ∀ (n : Nat) (f g : Nat → Q), (∀ i, i < n → f i = g i) → PivGau.pr f n = PivGau.pr g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show ratR.mul (f n) (PivGau.pr f n) = ratR.mul (g n) (PivGau.pr g n)
    rw [h n (Nat.lt_succ_self n), pr_ext n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem pr_spl (a : Nat) (g : Nat → Q) : ∀ b : Nat, PivGau.pr g (a + b) = ratR.mul (PivGau.pr (fun i => g (a + i)) b) (PivGau.pr g a)
  | 0 => (ratR.one_mul _).symm
  | b + 1 => by
    show ratR.mul (g (a + b)) (PivGau.pr g (a + b)) = ratR.mul (ratR.mul (g (a + b)) (PivGau.pr (fun i => g (a + i)) b)) (PivGau.pr g a)
    rw [pr_spl a g b]
    lib_ring

/-- the first factor taken out -/
theorem pr_fst (g : Nat → Q) : ∀ b : Nat, PivGau.pr g (b + 1) = ratR.mul (g 0) (PivGau.pr (fun i => g (i + 1)) b)
  | 0 => rfl
  | b + 1 => by
    show ratR.mul (g (b + 1)) (PivGau.pr g (b + 1)) = ratR.mul (g 0) (ratR.mul (g (b + 1)) (PivGau.pr (fun i => g (i + 1)) b))
    rw [pr_fst g b]
    lib_ring

/-! ## numbered products -/

/-- a sum and a product over the same places with the same numbering -/
def Np {X : Type} (s p : (X → Q) → Q) (V : Nat) : Prop := ∃ (κ : Nat → X) (κ' : X → Nat), Nm' s V κ κ' ∧ ∀ f : X → Q, p f = PivGau.pr (fun i => f (κ i)) V

/-- two copies of a product -/
def qd {X Y : Type} (s : (X → Q) → Q) (t : (Y → Q) → Q) (f : Sum X Y → Q) : Q := ratR.mul (s (fun x => f (Sum.inl x))) (t (fun y => f (Sum.inr y)))

/-- the product over the places of a ring -/
def pp : (j : Nat) → (Pt j → Q) → Q
  | 0, f => f ()
  | j + 1, f => qd (pp j) (pp j) f

theorem np_u : Np (ps 0) (pp 0) 1 := ⟨fun _ => (), fun _ => 0, ⟨fun _ => Nat.lt_succ_self 0, fun _ => rfl,
  fun i h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)).symm, fun f => by
    show f () = ratR.add (f ()) ratR.zero
    lib_ring⟩, fun f => by
    show f () = ratR.mul (f ()) ratR.one
    lib_ring⟩

theorem np_e {X Z : Type} {s p : (X → Q) → Q} {t q : (Z → Q) → Q} {V : Nat} (e : X → Z) (e' : Z → X) (a : ∀ z, e (e' z) = z) (b : ∀ x, e' (e x) = x) (h : ∀ f : Z → Q, t f = s (fun x => f (e x)))
    (h' : ∀ f : Z → Q, q f = p (fun x => f (e x))) (n : Np s p V) : Np t q V := by
  obtain ⟨κ, κ', ⟨h1, h2, h3, h4⟩, h5⟩ := n
  refine ⟨fun i => e (κ i), fun z => κ' (e' z), ⟨fun z => h1 _, fun z => ?_, fun i hi => ?_, fun f => (h f).trans (h4 _)⟩, fun f => (h' f).trans (h5 _)⟩
  · exact (congrArg e (h2 _)).trans (a z)
  · exact (congrArg κ' (b _)).trans (h3 i hi)

theorem np_d {X Y : Type} {s p : (X → Q) → Q} {t q : (Y → Q) → Q} {V M : Nat} (n : Np s p V) (n' : Np t q M) : Np (sd s t) (qd p q) (V + M) := by
  obtain ⟨κ, κ', ⟨h1, h2, h3, h4⟩, h5⟩ := n
  obtain ⟨ν, ν', ⟨k1, k2, k3, k4⟩, k5⟩ := n'
  have lo : ∀ i, i < V → pick (Sum.inl (κ i)) (Sum.inr (ν (i - V))) (Nat.decLt i V) = (Sum.inl (κ i) : Sum X Y) := fun i hi => pick_t _ _ hi _
  have hi' : ∀ i, pick (Sum.inl (κ (V + i))) (Sum.inr (ν (V + i - V))) (Nat.decLt (V + i) V) = (Sum.inr (ν i) : Sum X Y) := fun i => by
    rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right V i)), PivCat.sb_ad]
  refine ⟨fun i => pick (Sum.inl (κ i)) (Sum.inr (ν (i - V))) (Nat.decLt i V), fun z => Sum.casesOn z κ' (fun y => V + ν' y), ⟨fun z => ?_, fun z => ?_, fun i hi => ?_, fun f => ?_⟩, fun f => ?_⟩
  · cases z with
    | inl x => exact Nat.lt_of_lt_of_le (h1 x) (Nat.le_add_right V M)
    | inr y => exact Nat.add_lt_add_left (k1 y) V
  · cases z with
    | inl x => exact (lo _ (h1 x)).trans (congrArg Sum.inl (h2 x))
    | inr y => exact (hi' _).trans (congrArg Sum.inr (k2 y))
  · cases Nat.lt_or_ge i V with
    | inl l =>
      dsimp only
      rw [lo i l]
      exact h3 i l
    | inr l =>
      have e : V + (i - V) = i := LibNatSub.add_sub_of_le l
      generalize i - V = k at e
      subst e
      dsimp only
      rw [hi' k]
      show V + ν' (ν k) = V + k
      rw [k3 k (Nat.lt_of_add_lt_add_left hi)]
  · rw [BoxPiv.su_spl, ratR.add_comm]
    refine congr (congrArg ratR.add ?_) ?_
    · exact (h4 _).trans (ModeSum.su_ext V _ _ (fun i hi => congrArg f (lo i hi).symm))
    · exact (k4 _).trans (ModeSum.su_ext M _ _ (fun i _ => congrArg f (hi' i).symm))
  · rw [pr_spl, ratR.mul_comm]
    refine congr (congrArg ratR.mul ?_) ?_
    · exact (h5 _).trans (pr_ext V _ _ (fun i hi => congrArg f (lo i hi).symm))
    · exact (k5 _).trans (pr_ext M _ _ (fun i _ => congrArg f (hi' i).symm))

theorem np_ps : ∀ j, Np (ps j) (pp j) (nj j 1)
  | 0 => np_u
  | j + 1 => np_d (np_ps j) (np_ps j)

theorem np_p {Y : Type} {s p : (Y → Q) → Q} {V : Nat} (n : Np s p V) : ∀ j, Np (sp (ps j) s) (sp (pp j) p) (nj j V)
  | 0 => np_e (fun y => ((), y)) (fun p => p.2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) n
  | j + 1 => np_e (s := sd (sp (ps j) s) (sp (ps j) s)) (p := qd (sp (pp j) p) (sp (pp j) p)) (X := Sum (Pt j × Y) (Pt j × Y)) (Z := Pt (j + 1) × Y)
      (fun z => Sum.casesOn z (fun p => (Sum.inl p.1, p.2)) (fun p => (Sum.inr p.1, p.2)))
      (fun p => Sum.casesOn (motive := fun _ => Sum (Pt j × Y) (Pt j × Y)) p.1 (fun x => Sum.inl (x, p.2)) (fun x => Sum.inr (x, p.2)))
      (fun p => by
        obtain ⟨x, y⟩ := p
        cases x <;> rfl) (fun z => by cases z <;> rfl) (fun _ => rfl) (fun _ => rfl) (np_d (np_p n j) (np_p n j))

/-! ## no dependence on the numbering -/

/-- the diagonal form -/
def dg (φ : Nat → Q) : (n : Nat) → PD n
  | 0 => ()
  | n + 1 => ((φ n, zc n), dg φ n)

theorem dg_pd (φ : Nat → Q) : ∀ n, pd n (dg φ n) = PivGau.pr φ n
  | 0 => rfl
  | n + 1 => congrArg (ratR.mul (φ n)) (dg_pd φ n)

theorem dg_ok (φ : Nat → Q) : ∀ n, (∀ i, i < n → YMChain.Pos ratR ratO (φ i)) → ok n (dg φ n)
  | 0, _ => trivial
  | n + 1, h => ⟨h n (Nat.lt_succ_self n), dg_ok φ n (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

theorem dg_S (φ x : Nat → Q) : ∀ n, S n (dg φ n) (tv n x) = su n (fun i => ratR.mul (φ i) (ratR.mul (x i) (x i)))
  | 0 => rfl
  | n + 1 => by
    show ratR.add (ratR.mul (φ n) (ratR.mul (ratR.add (x n) (ev n (zc n) (tv n x))) (ratR.add (x n) (ev n (zc n) (tv n x))))) (S n (dg φ n) (tv n x)) = ratR.add (ratR.mul (φ n) (ratR.mul (x n) (x n))) (su n (fun i => ratR.mul (φ i) (ratR.mul (x i) (x i))))
    rw [dg_S φ x n, zc_ev]
    lib_ring

/-- **two numberings give the same product** -/
theorem same {X : Type} {s : (X → Q) → Q} {V : Nat} {κ ν : Nat → X} {κ' ν' : X → Nat} (h : Nm' s V κ κ') (k : Nm' s V ν ν') (f : X → Q) (hf : ∀ x, YMChain.Pos ratR ratO (f x)) :
    PivGau.pr (fun i => f (κ i)) V = PivGau.pr (fun i => f (ν i)) V := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := k
  have a : Is V (dg (fun i => f (κ i)) V) (fun x => su V (fun i => ratR.mul (f (κ i)) (ratR.mul (x i) (x i)))) := ⟨dg_ok _ V (fun i _ => hf _), fun x => dg_S _ x V⟩
  have b : Is V (dg (fun i => f (ν i)) V) (fun x => su V (fun i => ratR.mul (f (κ i)) (ratR.mul (x (ν' (κ i))) (x (ν' (κ i)))))) := ⟨dg_ok _ V (fun i _ => hf _), fun x => by
    refine (dg_S _ x V).trans ?_
    refine (ModeSum.su_ext V _ (fun i => ratR.mul (f (ν i)) (ratR.mul (x (ν' (ν i))) (x (ν' (ν i))))) (fun i hi => by rw [k3 i hi])).trans ?_
    exact (k4 (fun z => ratR.mul (f z) (ratR.mul (x (ν' z)) (x (ν' z))))).symm.trans (h4 _)⟩
  have c := PivPer.per V _ _ _ (fun i => ν' (κ i)) (fun i _ => k1 _) (fun i j hi hj e => by
    have e1 := congrArg ν e
    rw [k2, k2] at e1
    have e2 := congrArg κ' e1
    rw [h3 i hi, h3 j hj] at e2
    exact e2) a b
  rw [dg_pd, dg_pd] at c
  exact c.symm

/-! ## the shells of a ring -/

/-- a product over the places in terms of their numbers -/
theorem pp_ex : ∀ (j : Nat) (f : Nat → Q), pp j (fun x => f (ex j x)) = PivGau.pr f (nj j 1)
  | 0, f => by
    show f 0 = ratR.mul (f 0) ratR.one
    lib_ring
  | j + 1, f => by
    show ratR.mul (pp j (fun x => f (ex j x + ex j x))) (pp j (fun x => f (ex j x + ex j x + 1))) = PivGau.pr f (nj j 1 + nj j 1)
    rw [pp_ex j (fun n => f (n + n)), pp_ex j (fun n => f (n + n + 1))]
    generalize nj j 1 = n
    induction n with
    | zero => exact ratR.one_mul _
    | succ n i =>
      have e : n + 1 + (n + 1) = n + n + 1 + 1 := by lib_nat
      rw [e]
      show ratR.mul (ratR.mul (f (n + n)) (PivGau.pr (fun n => f (n + n)) n)) (ratR.mul (f (n + n + 1)) (PivGau.pr (fun n => f (n + n + 1)) n)) = ratR.mul (f (n + n + 1)) (ratR.mul (f (n + n)) (PivGau.pr f (n + n)))
      rw [← i]
      lib_ring

theorem beq_t : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_t a b h)

theorem en2_n (h j : Nat) (n : j ≠ h) : en2 h j = [j, sb (h + h) j] := by
  unfold en2
  cases e : Nat.beq j h with
  | true => exact absurd (beq_t j h e) n
  | false => rfl

theorem en2_e (h : Nat) : en2 h h = [h] := by
  unfold en2
  rw [WSplit.beq_self]

theorem up_low (h : Nat) (f : Nat → Q) : ∀ J c, J < h → c + J = h + h → GaussLoss.pr ratR f (up (en2 h) J) = ratR.mul (PivGau.pr f (J + 1)) (PivGau.pr (fun i => f (c + i)) J)
  | 0, _, _, _ => by
    show ratR.mul (f 0) ratR.one = ratR.mul (ratR.mul (f 0) ratR.one) ratR.one
    lib_ring
  | J + 1, c, hJ, hc => by
    have hc' : c + 1 + J = h + h := by
      rw [← hc]
      lib_nat
    have s : sb (h + h) (J + 1) = c := by
      rw [← hc]
      exact sb_eq c (J + 1)
    show GaussLoss.pr ratR f (up (en2 h) J ++ en2 h (J + 1)) = _
    rw [pr_app, up_low h f J (c + 1) (Nat.lt_of_succ_lt hJ) hc', en2_n h (J + 1) (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hJ (Nat.le_of_eq e.symm))), s, pr_fst (fun i => f (c + i)) J]
    have q : PivGau.pr (fun i => f (c + 1 + i)) J = PivGau.pr (fun i => f (c + (i + 1))) J := pr_ext J _ _ (fun i _ => congrArg f (by lib_nat))
    rw [q]
    show ratR.mul (ratR.mul (PivGau.pr f (J + 1)) (PivGau.pr (fun i => f (c + (i + 1))) J)) (ratR.mul (f (J + 1)) (ratR.mul (f c) ratR.one)) = ratR.mul (ratR.mul (f (J + 1)) (PivGau.pr f (J + 1))) (ratR.mul (f c) (PivGau.pr (fun i => f (c + (i + 1))) J))
    generalize PivGau.pr f (J + 1) = x
    generalize PivGau.pr (fun i => f (c + (i + 1))) J = y
    lib_ring

/-- the shells contain every number below 2 h once -/
theorem up_all (J : Nat) (f : Nat → Q) : GaussLoss.pr ratR f (up (en2 (J + 1)) (J + 1)) = PivGau.pr f (J + 1 + (J + 1)) := by
  show GaussLoss.pr ratR f (up (en2 (J + 1)) J ++ en2 (J + 1) (J + 1)) = _
  rw [pr_app, up_low (J + 1) f J (J + 1 + 1) (Nat.lt_succ_self J) (by lib_nat), en2_e, pr_spl (J + 1) f (J + 1), pr_fst (fun i => f (J + 1 + i)) J]
  have q : PivGau.pr (fun i => f (J + 1 + 1 + i)) J = PivGau.pr (fun i => f (J + 1 + (i + 1))) J := pr_ext J _ _ (fun i _ => congrArg f (by lib_nat))
  rw [q]
  show ratR.mul (ratR.mul (PivGau.pr f (J + 1)) (PivGau.pr (fun i => f (J + 1 + (i + 1))) J)) (ratR.mul (f (J + 1)) ratR.one) = ratR.mul (ratR.mul (f (J + 1)) (PivGau.pr (fun i => f (J + 1 + (i + 1))) J)) (PivGau.pr f (J + 1))
  generalize PivGau.pr f (J + 1) = x
  generalize PivGau.pr (fun i => f (J + 1 + (i + 1))) J = y
  lib_ring

theorem pt_li (j : Nat) (f : Nat → Q) : pp (j + 1) (fun x => f (ex (j + 1) x)) = GaussLoss.pr ratR f (up (en2 (nj j 1)) (nj j 1)) := by
  rw [pp_ex]
  show PivGau.pr f (nj j 1 + nj j 1) = _
  obtain ⟨J, e⟩ := BoxModes.exi 1 _ (OnePt.nj_1 j)
  have e' : nj j 1 = J + 1 := e.symm.trans (Nat.add_comm 1 J)
  rw [e', up_all]

/-! ## triples -/

theorem lp_ext {A : Type} (f g : A → Q) (h : ∀ a, f a = g a) : ∀ l : List A, GaussLoss.pr ratR f l = GaussLoss.pr ratR g l
  | [] => rfl
  | a :: l => by
    show ratR.mul (f a) (GaussLoss.pr ratR f l) = ratR.mul (g a) (GaussLoss.pr ratR g l)
    rw [h a, lp_ext f g h l]

theorem lp_li {A B : Type} (g : B → Q) (f : A → List B) : ∀ l : List A, GaussLoss.pr ratR g (li f l) = GaussLoss.pr ratR (fun a => GaussLoss.pr ratR g (f a)) l
  | [] => rfl
  | a :: l => by
    show GaussLoss.pr ratR g (f a ++ li f l) = ratR.mul (GaussLoss.pr ratR g (f a)) (GaussLoss.pr ratR (fun a => GaussLoss.pr ratR g (f a)) l)
    rw [pr_app, lp_li g f l]

theorem lp_mp {A B : Type} (g : B → Q) (f : A → B) : ∀ l : List A, GaussLoss.pr ratR g (mp f l) = GaussLoss.pr ratR (fun a => g (f a)) l
  | [] => rfl
  | a :: l => congrArg (ratR.mul (g (f a))) (lp_mp g f l)

theorem lp_tri {A B : Type} (g : B → Q) (F : A → A → A → B) (X Y Z : List A) :
    GaussLoss.pr ratR g (tri F X Y Z) = GaussLoss.pr ratR (fun a => GaussLoss.pr ratR (fun b => GaussLoss.pr ratR (fun c => g (F a b c)) Z) Y) X :=
  (lp_li g _ X).trans (lp_ext _ _ (fun _ => (lp_li g _ Y).trans (lp_ext _ _ (fun _ => lp_mp g _ Z) Y)) X)

theorem pp_x : ∀ (j : Nat) (f g : Pt j → Q), (∀ x, f x = g x) → pp j f = pp j g
  | 0, _, _, h => h ()
  | j + 1, f, g, h => by
    show ratR.mul (pp j (fun x => f (Sum.inl x))) (pp j (fun x => f (Sum.inr x))) = ratR.mul (pp j (fun x => g (Sum.inl x))) (pp j (fun x => g (Sum.inr x)))
    rw [pp_x j _ _ (fun x => h (Sum.inl x)), pp_x j _ _ (fun x => h (Sum.inr x))]

/-- **the product over the triples of places** -/
theorem tri_li (j : Nat) (φ : Q → Q) (s1 s2 s3 : Nat → Q) :
    sp (pp (j + 1)) (sp (pp (j + 1)) (pp (j + 1))) (fun p => φ (mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) p)) =
      ratR.mul (φ (ms ratR s1 s2 s3 0 0 0)) (GaussLoss.pr ratR φ (flat (sh (en2 (nj j 1)) (ms ratR s1 s2 s3)) (nj j 1))) := by
  refine Eq.trans ?_ (TwShell.cube_eq ratR (en2 (nj j 1)) (ms ratR s1 s2 s3) φ (nj j 1))
  rw [lp_tri]
  refine Eq.trans ?_ (pt_li j (fun a => GaussLoss.pr ratR (fun b => GaussLoss.pr ratR (fun c => φ (ms ratR s1 s2 s3 a b c)) (up (en2 (nj j 1)) (nj j 1))) (up (en2 (nj j 1)) (nj j 1))))
  refine pp_x (j + 1) _ _ (fun x => ?_)
  refine Eq.trans ?_ (pt_li j (fun b => GaussLoss.pr ratR (fun c => φ (ms ratR s1 s2 s3 (ex (j + 1) x) b c)) (up (en2 (nj j 1)) (nj j 1))))
  refine pp_x (j + 1) _ _ (fun y => ?_)
  exact pt_li j (fun c => φ (ms ratR s1 s2 s3 (ex (j + 1) x) (ex (j + 1) y) c))

/-- **the product over all modes of a slice in any numbering** -/
theorem slice_pr (j : Nat) (φ : Q → Q) (s1 s2 s3 : Nat → Q) (hφ : ∀ a b c, YMChain.Pos ratR ratO (φ (ms ratR s1 s2 s3 a b c))) (V : Nat)
    (κ : Nat → Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1)))) (κ' : Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) → Nat)
    (hV : V = nj (j + 1) (nj (j + 1) (nj (j + 1) 1)) + nj (j + 1) (nj (j + 1) (nj (j + 1) 1)))
    (hN : Nm' (sd (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1))))) V κ κ') :
    PivGau.pr (fun k => φ (mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) (pl (κ k)))) V =
      ratR.mul (ratR.mul (φ (ms ratR s1 s2 s3 0 0 0)) (GaussLoss.pr ratR φ (flat (sh (en2 (nj j 1)) (ms ratR s1 s2 s3)) (nj j 1))))
        (ratR.mul (φ (ms ratR s1 s2 s3 0 0 0)) (GaussLoss.pr ratR φ (flat (sh (en2 (nj j 1)) (ms ratR s1 s2 s3)) (nj j 1)))) := by
  subst hV
  have n := np_p (np_p (np_ps (j + 1)) (j + 1)) (j + 1)
  obtain ⟨ν, ν', a, b⟩ := np_d n n
  have c := same hN a (fun z => φ (mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) (pl z))) (fun z => hφ (ex (j + 1) (pl z).1) (ex (j + 1) (pl z).2.1) (ex (j + 1) (pl z).2.2))
  refine c.trans ((b (fun z => φ (mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) (pl z)))).symm.trans ?_)
  have t := tri_li j φ s1 s2 s3
  exact congr (congrArg ratR.mul t) t

end ProdNum
#print axioms ProdNum.pr_ext
#print axioms ProdNum.pr_spl
#print axioms ProdNum.pr_fst
#print axioms ProdNum.np_u
#print axioms ProdNum.np_e
#print axioms ProdNum.np_d
#print axioms ProdNum.np_ps
#print axioms ProdNum.np_p
#print axioms ProdNum.dg_pd
#print axioms ProdNum.dg_ok
#print axioms ProdNum.dg_S
#print axioms ProdNum.same
#print axioms ProdNum.pp_ex
#print axioms ProdNum.beq_t
#print axioms ProdNum.en2_n
#print axioms ProdNum.en2_e
#print axioms ProdNum.up_low
#print axioms ProdNum.up_all
#print axioms ProdNum.pt_li
#print axioms ProdNum.lp_ext
#print axioms ProdNum.lp_li
#print axioms ProdNum.lp_mp
#print axioms ProdNum.lp_tri
#print axioms ProdNum.pp_x
#print axioms ProdNum.tri_li
#print axioms ProdNum.slice_pr
