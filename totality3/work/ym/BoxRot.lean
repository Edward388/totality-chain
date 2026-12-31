/-
  ym/BoxRot — T45, CL1-b3 (Band0, region of BandP, step 47m-15cn): **the half turn at every link, in the numbers of the box**.
  A link off the tree has two numbers for its plane part, given by the numbering T, and one for its axis part, given by S.
    num      the number of a plane part; num_e num_lt num_inj; fB_num
    cov      a link is on the tree or is the link of a number l < S.b;  each: every number below T.b + S.b belongs to one link off the tree
    Ro       the half turns at all links off the tree
    mot      **the pairs and the axis numbers of Ro x are the half turns of those of x, at every link**
    ro_inv ro_su ro_ad ro_ro   Ro keeps the pivots and |x|², is additive, and is its own inverse
  These are the hypotheses on the linear map in ym/BoxUp.  The use for a base in another direction is not carried out here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HalfTurn
import ym.GridBox

namespace BoxRot

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll FreeLnk AxOne GridBox
open PivFun (su)
open CurlPiv (cj_1 cj_2)
open RootLow (cj)
open HalfTurn (dt al Nd)

section
variable {i j : Nat} (T : Trs i j)

/-- the number of a plane part -/
def num (d : Nat) (x : Sum (Bx i j) (Bx i j)) : Nat := T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) - (T.v + T.v)

/-- the site of a plane part -/
def ste : Sum (Bx i j) (Bx i j) → Bx i j
  | Sum.inl z => z
  | Sum.inr z => z

theorem num_e (d : Nat) (hd : d < 4) (x : Sum (Bx i j) (Bx i j)) (h : ¬ Tz T d (ste x)) : T.v + T.v + num T d x = T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) := by
  cases Nat.lt_or_ge (T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)) (T.v + T.v) with
  | inl q =>
    obtain ⟨z, h1, h2⟩ := in_t T d hd x q
    refine absurd ?_ h
    cases h2 with
    | inl e => rw [e]; exact h1
    | inr e => rw [e]; exact h1
  | inr q => exact LibNatSub.add_sub_of_le q

theorem num_lt (d : Nat) (hd : d < 4) (x : Sum (Bx i j) (Bx i j)) (h : ¬ Tz T d (ste x)) : num T d x < T.b := by
  have lt := T.hb.lt d _ hd ((roots T.hN).1 x)
  rw [← num_e T d hd x h] at lt
  exact Nat.lt_of_add_lt_add_left lt

theorem num_inj (d d' : Nat) (hd : d < 4) (hd' : d' < 4) (x x' : Sum (Bx i j) (Bx i j)) (h : ¬ Tz T d (ste x)) (h' : ¬ Tz T d' (ste x')) (e : num T d x = num T d' x') : d = d' ∧ x = x' := by
  have N := roots T.hN
  have a := num_e T d hd x h
  rw [e, num_e T d' hd' x' h'] at a
  obtain ⟨e1, e2⟩ := T.hb.val d _ hd (N.1 x)
  obtain ⟨f1, f2⟩ := T.hb.val d' _ hd' (N.1 x')
  rw [← a] at e1 e2
  refine ⟨e1.symm.trans f1, ?_⟩
  have b := congrArg (Kr T.v T.κ) (e2.symm.trans f2)
  rw [N.2.1, N.2.1] at b
  exact b

theorem fB_num (B : Nat → Q) (d : Nat) (hd : d < 4) (x : Sum (Bx i j) (Bx i j)) (h : ¬ Tz T d (ste x)) : fB T B d x = B (num T d x) := by
  show cj (T.v + T.v) (fun _ => ratR.zero) B (T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)) = _
  rw [← num_e T d hd x h]
  exact cj_2 _ _ _

variable {T} (S : Sg T)

/-- the direction and the site of the link l -/
def dr (l : Nat) : Nat := S.t1 (T.v + l)
def si (l : Nat) : Bx i j := T.κ (S.t2 (T.v + l))

theorem cov (d : Nat) (hd : d < 4) (z : Bx i j) : Tz T d z ∨ ∃ l, l < S.b ∧ dr S l = d ∧ si S l = z := by
  have N := N1 T
  obtain ⟨e1, e2⟩ := S.hb.val d _ hd (N.1 z)
  have lt := S.hb.lt d _ hd (N.1 z)
  cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
  | inl q => exact Or.inl (in1 S d hd z q)
  | inr q =>
    generalize S.σ ((1 + T.v) * d + T.κ' z) = l at q e1 e2 lt
    have e : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
    generalize l - T.v = k at e
    subst e
    refine Or.inr ⟨k, Nat.lt_of_add_lt_add_left lt, e1, ?_⟩
    show T.κ (S.t2 (T.v + k)) = z
    rw [e2, N.2.1 z]

/-- the links off the tree -/
abbrev Lk : Type := { l : Nat // l < S.b }

def pn (c : Lk S) : Nat := num T (dr S c.1) (Sum.inl (si S c.1))
def qn (c : Lk S) : Nat := num T (dr S c.1) (Sum.inr (si S c.1))
def rn (c : Lk S) : Nat := T.b + c.1

theorem d4 (c : Lk S) : dr S c.1 < 4 := (off S c.1 c.2).1
theorem nt (c : Lk S) : ¬ Tz T (dr S c.1) (si S c.1) := (off S c.1 c.2).2

theorem pn_lt (c : Lk S) : pn S c < T.b := num_lt T _ (d4 S c) _ (nt S c)
theorem qn_lt (c : Lk S) : qn S c < T.b := num_lt T _ (d4 S c) _ (nt S c)

theorem hpq (c d : Lk S) : pn S c ≠ qn S d := fun e => by
  have h := (num_inj T _ _ (d4 S c) (d4 S d) (Sum.inl (si S c.1)) (Sum.inr (si S d.1)) (nt S c) (nt S d) e).2
  cases h
theorem hpr (c d : Lk S) : pn S c ≠ rn S d := fun e => by
  have l := pn_lt S c
  rw [e] at l
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) l)
theorem hqr (c d : Lk S) : qn S c ≠ rn S d := fun e => by
  have l := qn_lt S c
  rw [e] at l
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) l)

theorem lk_ext (c d : Lk S) (e : c.1 = d.1) : c = d := by
  cases c with | mk c hc =>
  cases d with | mk d hd =>
  have e' : c = d := e
  subst e'
  rfl

theorem lk_ds (c d : Lk S) (e : dr S c.1 = dr S d.1) (e' : si S c.1 = si S d.1) : c = d := by
  refine lk_ext S c d (TreeLink.ad_c T.v _ _ ?_)
  obtain ⟨_, h2, h3⟩ := S.hb.inv (T.v + c.1) (Nat.add_lt_add_left c.2 _)
  obtain ⟨_, k2, k3⟩ := S.hb.inv (T.v + d.1) (Nat.add_lt_add_left d.2 _)
  have a : S.t1 (T.v + c.1) = S.t1 (T.v + d.1) := e
  have b := congrArg T.κ' (show T.κ (S.t2 (T.v + c.1)) = T.κ (S.t2 (T.v + d.1)) from e')
  rw [(N1 T).2.2.1 _ h2, (N1 T).2.2.1 _ k2] at b
  rw [a, b, k3] at h3
  exact h3.symm

theorem ip (c d : Lk S) (e : pn S c = pn S d) : c = d := by
  obtain ⟨a, b⟩ := num_inj T _ _ (d4 S c) (d4 S d) (Sum.inl (si S c.1)) (Sum.inl (si S d.1)) (nt S c) (nt S d) e
  exact lk_ds S c d a (Sum.inl.inj b)
theorem iq (c d : Lk S) (e : qn S c = qn S d) : c = d := by
  obtain ⟨a, b⟩ := num_inj T _ _ (d4 S c) (d4 S d) (Sum.inr (si S c.1)) (Sum.inr (si S d.1)) (nt S c) (nt S d) e
  exact lk_ds S c d a (Sum.inr.inj b)
theorem ir (c d : Lk S) (e : rn S c = rn S d) : c = d := lk_ext S c d (TreeLink.ad_c T.b _ _ e)

/-- the list of the links off the tree -/
def ls : (m : Nat) → m ≤ S.b → List (Lk S)
  | 0, _ => []
  | m + 1, h => ⟨m, h⟩ :: ls m (Nat.le_of_succ_le h)

theorem ls_lt : ∀ (m : Nat) (h : m ≤ S.b) (c : Lk S), c ∈ ls S m h → c.1 < m
  | 0, _, _, k => nomatch k
  | m + 1, h, c, k => by
    cases k with
    | head => exact Nat.lt_succ_self m
    | tail _ k' => exact Nat.lt_succ_of_lt (ls_lt m _ c k')

theorem ls_in : ∀ (m : Nat) (h : m ≤ S.b) (c : Lk S), c.1 < m → c ∈ ls S m h
  | 0, _, _, k => absurd k (Nat.not_lt_zero _)
  | m + 1, h, c, k => by
    cases Nat.lt_or_ge c.1 m with
    | inl q => exact List.Mem.tail _ (ls_in m _ c q)
    | inr q =>
      have e := lk_ext S c ⟨m, h⟩ (Nat.le_antisymm (Nat.le_of_lt_succ k) q)
      rw [e]
      exact List.Mem.head _

theorem ls_nd : ∀ (m : Nat) (h : m ≤ S.b), Nd (ls S m h)
  | 0, _ => True.intro
  | m + 1, h => ⟨fun k => Nat.lt_irrefl m (ls_lt S m _ ⟨m, h⟩ k), ls_nd m _⟩

variable (a b t : Q)

/-- **the half turns at all links off the tree** -/
def Ro (x : Nat → Q) : Nat → Q := al (pn S) (qn S) (rn S) a b t (ls S S.b (Nat.le_refl _)) x

theorem ro_in (x : Nat → Q) (c : Lk S) :
    Ro S a b t x (pn S c) = ratR.add (ratR.mul a (dt a b t (x (pn S c)) (x (qn S c)) (x (rn S c)))) (ratR.neg (x (pn S c))) ∧
    Ro S a b t x (qn S c) = ratR.add (ratR.mul b (dt a b t (x (pn S c)) (x (qn S c)) (x (rn S c)))) (ratR.neg (x (qn S c))) ∧
    Ro S a b t x (rn S c) = ratR.add (dt a b t (x (pn S c)) (x (qn S c)) (x (rn S c))) (ratR.neg (x (rn S c))) :=
  HalfTurn.al_in (pn S) (qn S) (rn S) a b t (hpq S) (hpr S) (hqr S) (ip S) (iq S) (ir S) x _ (ls_nd S _ _) c (ls_in S _ _ c c.2)

/-- the pairs and the axis number of a link off the tree -/
theorem val (x : Nat → Q) (c : Lk S) : pf T x (dr S c.1, si S c.1) = (x (pn S c), x (qn S c)) ∧ gB S (ca T x) (dr S c.1) (si S c.1) = x (rn S c) := by
  refine ⟨?_, nb_gB S (ca T x) c.1 c.2⟩
  apply Prod.ext
  · exact fB_num T x _ (d4 S c) (Sum.inl (si S c.1)) (nt S c)
  · exact fB_num T x _ (d4 S c) (Sum.inr (si S c.1)) (nt S c)

/-- **the motion at every link is turned** -/
theorem mot (x : Nat → Q) (d : Nat) (hd : d < 4) (z : Bx i j) :
    (pf T (Ro S a b t x) (d, z)).1 = ratR.add (ratR.mul a (dt a b t (pf T x (d, z)).1 (pf T x (d, z)).2 (gB S (ca T x) d z))) (ratR.neg (pf T x (d, z)).1) ∧
    (pf T (Ro S a b t x) (d, z)).2 = ratR.add (ratR.mul b (dt a b t (pf T x (d, z)).1 (pf T x (d, z)).2 (gB S (ca T x) d z))) (ratR.neg (pf T x (d, z)).2) ∧
    gB S (ca T (Ro S a b t x)) d z = ratR.add (dt a b t (pf T x (d, z)).1 (pf T x (d, z)).2 (gB S (ca T x) d z)) (ratR.neg (gB S (ca T x) d z)) := by
  cases cov S d hd z with
  | inl h =>
    rw [pf_0 T _ d z h, pf_0 T _ d z h, gB_0 S _ d z h, gB_0 S _ d z h]
    unfold dt
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp only; lib_ring)
  | inr h =>
    obtain ⟨l, hl, e1, e2⟩ := h
    subst e1
    subst e2
    obtain ⟨v1, v2⟩ := val S x ⟨l, hl⟩
    obtain ⟨u1, u2⟩ := val S (Ro S a b t x) ⟨l, hl⟩
    obtain ⟨r1, r2, r3⟩ := ro_in S a b t x ⟨l, hl⟩
    rw [r1, r2] at u1
    rw [r3] at u2
    rw [u1, u2, v1, v2]
    exact ⟨rfl, rfl, rfl⟩

/-- every number belongs to a link off the tree -/
theorem each (l : Nat) (hl : l < T.b + S.b) : ∃ c : Lk S, l = pn S c ∨ l = qn S c ∨ l = rn S c := by
  cases Nat.lt_or_ge l T.b with
  | inr q =>
    have e : T.b + (l - T.b) = l := LibNatSub.add_sub_of_le q
    generalize l - T.b = k at e
    subst e
    exact ⟨⟨k, Nat.lt_of_add_lt_add_left hl⟩, Or.inr (Or.inr rfl)⟩
  | inl q =>
    have N := roots T.hN
    obtain ⟨h1, h2, h3⟩ := T.hb.inv (T.v + T.v + l) (Nat.add_lt_add_left q _)
    have key : ∀ x : Sum (Bx i j) (Bx i j), Kr T.v T.κ (T.t2 (T.v + T.v + l)) = x → l = num T (T.t1 (T.v + T.v + l)) x := fun x e => by
      unfold num
      rw [← e, N.2.2.1 _ h2, h3]
      exact (PivCat.sb_ad _ _).symm
    have nz : ∀ x : Sum (Bx i j) (Bx i j), Kr T.v T.κ (T.t2 (T.v + T.v + l)) = x → ¬ Tz T (T.t1 (T.v + T.v + l)) (ste x) := fun x e h => by
      have o := nb_pf T (fun _ => ratR.one) l q
      have p := pf_0 T (fun _ => ratR.one) _ _ h
      have o' : BoxPlq.mk (fun z => pf T (fun _ => ratR.one) (T.t1 (T.v + T.v + l), z)) (Kr T.v T.κ (T.t2 (T.v + T.v + l))) = ratR.one := o
      rw [e] at o'
      cases x with
      | inl z =>
        have o2 : (pf T (fun _ => ratR.one) (T.t1 (T.v + T.v + l), z)).1 = ratR.one := o'
        rw [show pf T (fun _ => ratR.one) (T.t1 (T.v + T.v + l), z) = (ratR.zero, ratR.zero) from p] at o2
        exact HaarGenS.one_ne o2.symm
      | inr z =>
        have o2 : (pf T (fun _ => ratR.one) (T.t1 (T.v + T.v + l), z)).2 = ratR.one := o'
        rw [show pf T (fun _ => ratR.one) (T.t1 (T.v + T.v + l), z) = (ratR.zero, ratR.zero) from p] at o2
        exact HaarGenS.one_ne o2.symm
    generalize Kr T.v T.κ (T.t2 (T.v + T.v + l)) = x at key nz
    have k := key x rfl
    have n := nz x rfl
    cases x with
    | inl z =>
      cases cov S _ h1 z with
      | inl h => exact absurd h n
      | inr h =>
        obtain ⟨m, hm, e1, e2⟩ := h
        refine ⟨⟨m, hm⟩, Or.inl (k.trans ?_)⟩
        rw [← e1, ← e2]
        rfl
    | inr z =>
      cases cov S _ h1 z with
      | inl h => exact absurd h n
      | inr h =>
        obtain ⟨m, hm, e1, e2⟩ := h
        refine ⟨⟨m, hm⟩, Or.inr (Or.inl (k.trans ?_))⟩
        rw [← e1, ← e2]
        rfl

variable (ht : ratR.mul t (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b))) = ratR.one)

include ht in
/-- **the pivots** -/
theorem ro_inv : RotPiv.Inv (T.b + S.b) (Ro S a b t) :=
  HalfTurn.al_inv (pn S) (qn S) (rn S) a b t (hpq S) (hpr S) (hqr S) (T.b + S.b) (fun c => Nat.lt_of_lt_of_le (pn_lt S c) (Nat.le_add_right _ _)) (fun c => Nat.lt_of_lt_of_le (qn_lt S c) (Nat.le_add_right _ _))
    (fun c => Nat.add_lt_add_left c.2 _) ht _

include ht in
/-- **the length** -/
theorem ro_su (x : Nat → Q) : su (T.b + S.b) (fun l => ratR.mul (Ro S a b t x l) (Ro S a b t x l)) = su (T.b + S.b) (fun l => ratR.mul (x l) (x l)) :=
  HalfTurn.al_su (pn S) (qn S) (rn S) a b t (hpq S) (hpr S) (hqr S) (T.b + S.b) (fun c => Nat.lt_of_lt_of_le (pn_lt S c) (Nat.le_add_right _ _)) (fun c => Nat.lt_of_lt_of_le (qn_lt S c) (Nat.le_add_right _ _))
    (fun c => Nat.add_lt_add_left c.2 _) ht x _

/-- Ro is additive -/
theorem ro_ad (x y : Nat → Q) (l : Nat) (hl : l < T.b + S.b) : Ro S a b t (fun k => ratR.add (x k) (y k)) l = ratR.add (Ro S a b t x l) (Ro S a b t y l) := by
  obtain ⟨c, h⟩ := each S l hl
  obtain ⟨r1, r2, r3⟩ := ro_in S a b t x c
  obtain ⟨s1, s2, s3⟩ := ro_in S a b t y c
  obtain ⟨u1, u2, u3⟩ := ro_in S a b t (fun k => ratR.add (x k) (y k)) c
  cases h with
  | inl e =>
    rw [e, r1, s1, u1]
    unfold dt
    lib_ring
  | inr h =>
    cases h with
    | inl e =>
      rw [e, r2, s2, u2]
      unfold dt
      lib_ring
    | inr e =>
      rw [e, r3, s3, u3]
      unfold dt
      lib_ring

include ht in
theorem dt_dt (x y z : Q) : dt a b t (ratR.add (ratR.mul a (dt a b t x y z)) (ratR.neg x)) (ratR.add (ratR.mul b (dt a b t x y z)) (ratR.neg y)) (ratR.add (dt a b t x y z) (ratR.neg z)) = dt a b t x y z := by
  have e : dt a b t x y z = ratR.mul (ratR.add t t) (ratR.add (ratR.add (ratR.mul a x) (ratR.mul b y)) z) := rfl
  generalize dt a b t x y z = D at e ⊢
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul t (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b)))) (ratR.add D D)) (ratR.neg (ratR.mul (ratR.add t t) (ratR.add (ratR.add (ratR.mul a x) (ratR.mul b y)) z)))) ?_ ?_
  · unfold dt
    lib_ring
  · rw [ht, ← e]
    lib_ring

include ht in
/-- **Ro is its own inverse** -/
theorem ro_ro (x : Nat → Q) (l : Nat) (hl : l < T.b + S.b) : Ro S a b t (Ro S a b t x) l = x l := by
  obtain ⟨c, h⟩ := each S l hl
  obtain ⟨r1, r2, r3⟩ := ro_in S a b t x c
  obtain ⟨u1, u2, u3⟩ := ro_in S a b t (Ro S a b t x) c
  rw [r1, r2, r3, dt_dt a b t ht] at u1 u2 u3
  cases h with
  | inl e =>
    rw [e, u1]
    lib_ring
  | inr h =>
    cases h with
    | inl e =>
      rw [e, u2]
      lib_ring
    | inr e =>
      rw [e, u3]
      lib_ring

include ht in
/-- the shift seen through Ro -/
theorem ro_sh (x y : Nat → Q) (l : Nat) (hl : l < T.b + S.b) : Ro S a b t (fun k => ratR.add (x k) (Ro S a b t y k)) l = ratR.add (Ro S a b t x l) (y l) := by
  rw [ro_ad S a b t x (Ro S a b t y) l hl, ro_ro S a b t ht y l hl]

end

end BoxRot
#print axioms BoxRot.num_e
#print axioms BoxRot.num_lt
#print axioms BoxRot.num_inj
#print axioms BoxRot.fB_num
#print axioms BoxRot.cov
#print axioms BoxRot.d4
#print axioms BoxRot.nt
#print axioms BoxRot.pn_lt
#print axioms BoxRot.qn_lt
#print axioms BoxRot.hpq
#print axioms BoxRot.hpr
#print axioms BoxRot.hqr
#print axioms BoxRot.lk_ext
#print axioms BoxRot.lk_ds
#print axioms BoxRot.ip
#print axioms BoxRot.iq
#print axioms BoxRot.ir
#print axioms BoxRot.ls_lt
#print axioms BoxRot.ls_in
#print axioms BoxRot.ls_nd
#print axioms BoxRot.ro_in
#print axioms BoxRot.val
#print axioms BoxRot.mot
#print axioms BoxRot.each
#print axioms BoxRot.ro_inv
#print axioms BoxRot.ro_su
#print axioms BoxRot.ro_ad
#print axioms BoxRot.dt_dt
#print axioms BoxRot.ro_ro
#print axioms BoxRot.ro_sh
