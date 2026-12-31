/-
  ym/GridNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15ee): **the three coordinates of every link of the box**.
  The points of the grid of ym/GridCfg are given by T.b + S.b numbers; T.b of them are the plane parts of the links off the tree and S.b the axis parts, in the orders of T and S.
    val      **the three numbers of the link m are the coordinates p m, q m and T.b + m**
    di       no coordinate is used twice
    cov      every coordinate is used
    sum      **so the grid sum of a product over the links of the box is the product of the sums over three numbers**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridBlk

namespace GridNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll
open RootLow (cj)
open CurlPiv (cj_1 cj_2)
open BoxPlq (mk)
open FreeLnk (Bx Tz fB pf nb in_t pf_0 nb_pf)
open AxOne (Sg N1 n1 in1 gB off nb_gB)
open PivGau (Vn JJ)
open PivGrid (J1)
open GridIt (fn)
open GridBlk (Pn Di blocks)
open LinkSum (S3)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- the link m: direction and site -/
def dd (m : Nat) : Nat := S.t1 (T.v + m)
def zz (m : Nat) : Bx i j := T.κ (S.t2 (T.v + m))
/-- the number of a plane part among all links -/
def L2 (T : Trs i j) (d : Nat) (x : Sum (Bx i j) (Bx i j)) : Nat := T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)
def p (m : Nat) : Nat := L2 T (dd S m) (Sum.inl (zz S m)) - (T.v + T.v)
def q (m : Nat) : Nat := L2 T (dd S m) (Sum.inr (zz S m)) - (T.v + T.v)
def r (T : Trs i j) (m : Nat) : Nat := T.b + m

theorem inl_i {A : Type} (a b : A) (h : (Sum.inl a : Sum A A) = Sum.inl b) : a = b := by
  injection h
theorem inr_i {A : Type} (a b : A) (h : (Sum.inr a : Sum A A) = Sum.inr b) : a = b := by
  injection h

/-- a link off the tree has its plane parts after the tree -/
theorem ge (m : Nat) (hm : m < S.b) (x : Sum (Bx i j) (Bx i j)) (hx : x = Sum.inl (zz S m) ∨ x = Sum.inr (zz S m)) : T.v + T.v ≤ L2 T (dd S m) x := by
  obtain ⟨h4, nt⟩ := off S m hm
  cases Nat.lt_or_ge (L2 T (dd S m) x) (T.v + T.v) with
  | inr h => exact h
  | inl h =>
    obtain ⟨z, tz, k⟩ := in_t T (dd S m) h4 x h
    refine absurd ?_ nt
    have e : z = zz S m := by
      cases hx with
      | inl a =>
        cases k with
        | inl b => exact inl_i _ _ (b.symm.trans a)
        | inr b => exact nomatch b.symm.trans a
      | inr a =>
        cases k with
        | inl b => exact nomatch b.symm.trans a
        | inr b => exact inr_i _ _ (b.symm.trans a)
    rw [e] at tz
    exact tz

theorem p_e (m : Nat) (hm : m < S.b) : T.v + T.v + p S m = L2 T (dd S m) (Sum.inl (zz S m)) := LibNatSub.add_sub_of_le (ge S m hm _ (Or.inl rfl))
theorem q_e (m : Nat) (hm : m < S.b) : T.v + T.v + q S m = L2 T (dd S m) (Sum.inr (zz S m)) := LibNatSub.add_sub_of_le (ge S m hm _ (Or.inr rfl))

theorem p_lt (m : Nat) (hm : m < S.b) : p S m < T.b := by
  have h := T.hb.lt (dd S m) _ (off S m hm).1 ((roots T.hN).1 (Sum.inl (zz S m)))
  change L2 T (dd S m) (Sum.inl (zz S m)) < _ at h
  rw [← p_e S m hm] at h
  exact Nat.lt_of_add_lt_add_left h
theorem q_lt (m : Nat) (hm : m < S.b) : q S m < T.b := by
  have h := T.hb.lt (dd S m) _ (off S m hm).1 ((roots T.hN).1 (Sum.inr (zz S m)))
  change L2 T (dd S m) (Sum.inr (zz S m)) < _ at h
  rw [← q_e S m hm] at h
  exact Nat.lt_of_add_lt_add_left h

/-- the number of a plane part determines it -/
theorem l2_i (d d' : Nat) (hd : d < 4) (hd' : d' < 4) (x x' : Sum (Bx i j) (Bx i j)) (h : L2 T d x = L2 T d' x') : d = d' ∧ x = x' := by
  have N := roots T.hN
  obtain ⟨a1, a2⟩ := T.hb.val d _ hd (N.1 x)
  obtain ⟨b1, b2⟩ := T.hb.val d' _ hd' (N.1 x')
  change T.t1 (L2 T d x) = d at a1
  change T.t2 (L2 T d x) = _ at a2
  change T.t1 (L2 T d' x') = d' at b1
  change T.t2 (L2 T d' x') = _ at b2
  rw [h] at a1 a2
  have e := congrArg (Kr T.v T.κ) (a2.symm.trans b2)
  rw [N.2.1 x, N.2.1 x'] at e
  exact ⟨a1.symm.trans b1, e⟩

/-- direction and site determine the link -/
theorem lnk (m l : Nat) (hm : m < S.b) (hl : l < S.b) (h1 : dd S m = dd S l) (h2 : zz S m = zz S l) : m = l := by
  obtain ⟨_, a2, a3⟩ := S.hb.inv (T.v + m) (Nat.add_lt_add_left hm _)
  obtain ⟨_, b2, b3⟩ := S.hb.inv (T.v + l) (Nat.add_lt_add_left hl _)
  have k := congrArg T.κ' h2
  change T.κ' (T.κ (S.t2 (T.v + m))) = T.κ' (T.κ (S.t2 (T.v + l))) at k
  rw [(N1 T).2.2.1 _ a2, (N1 T).2.2.1 _ b2] at k
  change S.t1 (T.v + m) = S.t1 (T.v + l) at h1
  rw [h1, k, b3] at a3
  exact (GridKey.can T.v l m a3).symm

theorem add_i (a m l : Nat) (h : a + m = a + l) : m = l := GridKey.can a m l h

/-- **no coordinate twice** -/
theorem di : Di (p S) (q S) (r T) S.b := fun m l hm hl => by
  have hm4 := (off S m hm).1
  have hl4 := (off S l hl).1
  have pr : ∀ a b, a < T.b → a ≠ T.b + b := fun a b h e => by
    rw [e] at h
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right T.b b) h)
  refine ⟨fun e => ?_, fun e => ?_, fun e => add_i _ _ _ e, fun e => ?_, pr _ _ (p_lt S m hm), pr _ _ (q_lt S m hm)⟩
  · have h : L2 T (dd S m) (Sum.inl (zz S m)) = L2 T (dd S l) (Sum.inl (zz S l)) := by rw [← p_e S m hm, ← p_e S l hl, e]
    obtain ⟨h1, h2⟩ := l2_i _ _ hm4 hl4 _ _ h
    exact lnk S m l hm hl h1 (inl_i _ _ h2)
  · have h : L2 T (dd S m) (Sum.inr (zz S m)) = L2 T (dd S l) (Sum.inr (zz S l)) := by rw [← q_e S m hm, ← q_e S l hl, e]
    obtain ⟨h1, h2⟩ := l2_i _ _ hm4 hl4 _ _ h
    exact lnk S m l hm hl h1 (inr_i _ _ h2)
  · have h : L2 T (dd S m) (Sum.inl (zz S m)) = L2 T (dd S l) (Sum.inr (zz S l)) := by rw [← p_e S m hm, ← q_e S l hl, e]
    exact nomatch (l2_i _ _ hm4 hl4 _ _ h).2

/-- **the three numbers of a link** -/
theorem val (x : Nat → Q) (m : Nat) (hm : m < S.b) : pf T x (dd S m, zz S m) = (x (p S m), x (q S m)) ∧ gB S (GridBox.ca T x) (dd S m) (zz S m) = x (r T m) := by
  refine ⟨Prod.ext ?_ ?_, nb_gB S (GridBox.ca T x) m hm⟩
  · show cj (T.v + T.v) (fun _ => ratR.zero) x (L2 T (dd S m) (Sum.inl (zz S m))) = x (p S m)
    rw [← p_e S m hm]
    exact cj_2 _ _ _
  · show cj (T.v + T.v) (fun _ => ratR.zero) x (L2 T (dd S m) (Sum.inr (zz S m))) = x (q S m)
    rw [← q_e S m hm]
    exact cj_2 _ _ _

/-- **every coordinate is used** -/
theorem cov (a : Nat) (ha : a < T.b + S.b) : ∃ m, m < S.b ∧ (a = p S m ∨ a = q S m ∨ a = r T m) := by
  cases Nat.lt_or_ge a T.b with
  | inr h =>
    have e : T.b + (a - T.b) = a := LibNatSub.add_sub_of_le h
    refine ⟨a - T.b, ?_, Or.inr (Or.inr e.symm)⟩
    rw [← e] at ha
    exact Nat.lt_of_add_lt_add_left ha
  | inl h =>
    have N := roots T.hN
    obtain ⟨h1, h2, h3⟩ := T.hb.inv (T.v + T.v + a) (Nat.add_lt_add_left h _)
    -- the pair with the number a is off the tree, or its number would be 0
    have nz := nb_pf T (fun _ => ratR.one) a h
    change mk (fun z => pf T (fun _ => ratR.one) (T.t1 (T.v + T.v + a), z)) (Kr T.v T.κ (T.t2 (T.v + T.v + a))) = ratR.one at nz
    have l2 : L2 T (T.t1 (T.v + T.v + a)) (Kr T.v T.κ (T.t2 (T.v + T.v + a))) = T.v + T.v + a := by
      show T.σ (_ + Kr' T.v T.κ' (Kr T.v T.κ (T.t2 (T.v + T.v + a)))) = _
      rw [N.2.2.1 _ h2, h3]
    generalize T.t1 (T.v + T.v + a) = d at h1 nz l2
    generalize Kr T.v T.κ (T.t2 (T.v + T.v + a)) = x at nz l2
    have fnd : ∀ z : Bx i j, (Tz T d z → False) → ∃ m, m < S.b ∧ dd S m = d ∧ zz S m = z := fun z nt => by
      have M := N1 T
      obtain ⟨e1, e2⟩ := S.hb.val d _ h1 (M.1 z)
      have lt := S.hb.lt d _ h1 (M.1 z)
      cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
      | inl k => exact (nt (in1 S d h1 z k)).elim
      | inr k =>
        generalize S.σ ((1 + T.v) * d + T.κ' z) = s at e1 e2 lt k
        have e : T.v + (s - T.v) = s := LibNatSub.add_sub_of_le k
        generalize s - T.v = m at e
        subst e
        refine ⟨m, Nat.lt_of_add_lt_add_left lt, e1, ?_⟩
        show T.κ (S.t2 (T.v + m)) = z
        rw [e2]
        exact M.2.1 z
    cases x with
    | inl z =>
      obtain ⟨m, hm, e1, e2⟩ := fnd z (fun tz => HaarGenS.one_ne (by
        rw [← nz]
        show (pf T (fun _ => ratR.one) (d, z)).1 = ratR.zero
        rw [pf_0 T _ d z tz]))
      refine ⟨m, hm, Or.inl ?_⟩
      have k := p_e S m hm
      rw [e1, e2, l2] at k
      exact (add_i _ _ _ k).symm
    | inr z =>
      obtain ⟨m, hm, e1, e2⟩ := fnd z (fun tz => HaarGenS.one_ne (by
        rw [← nz]
        show (pf T (fun _ => ratR.one) (d, z)).2 = ratR.zero
        rw [pf_0 T _ d z tz]))
      refine ⟨m, hm, Or.inr (Or.inl ?_)⟩
      have k := q_e S m hm
      rw [e1, e2, l2] at k
      exact (add_i _ _ _ k).symm

/-- **the grid sum over the box** -/
theorem sum (f : Nat → Nat → Nat → Nat → Q) (G : Nat) (x : Nat → Nat) :
    JJ (J1 G) (T.b + S.b) (fun z => Pn (fun m => f m (fn x (T.b + S.b) z (p S m)) (fn x (T.b + S.b) z (q S m)) (fn x (T.b + S.b) z (r T m))) S.b) = Pn (fun m => S3 G (f m)) S.b :=
  blocks (p S) (q S) (r T) f G (T.b + S.b) S.b x (di S)
    (fun m hm => ⟨Nat.lt_of_lt_of_le (p_lt S m hm) (Nat.le_add_right _ _), Nat.lt_of_lt_of_le (q_lt S m hm) (Nat.le_add_right _ _), Nat.add_lt_add_left hm _⟩) (cov S)
end

end GridNum
#print axioms GridNum.inl_i
#print axioms GridNum.inr_i
#print axioms GridNum.ge
#print axioms GridNum.p_e
#print axioms GridNum.q_e
#print axioms GridNum.p_lt
#print axioms GridNum.q_lt
#print axioms GridNum.l2_i
#print axioms GridNum.lnk
#print axioms GridNum.add_i
#print axioms GridNum.di
#print axioms GridNum.val
#print axioms GridNum.cov
#print axioms GridNum.sum
