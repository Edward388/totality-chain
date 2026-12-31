/-
  ym/FreeLnk — T45, CL1-b3 (Band0, region of BandP, step 47m-15bw): fields of pairs which vanish on the tree, and numbers.
  T is the tree of ym/TreeAll, common to all twists.  Links are (d, z), d < 4 and z a site.
    Tz      the links of the tree
    pf      the pairs of numbers B off the tree, nb the numbers of a field of pairs
    pf_0    pf B vanishes on the tree
    back    **a field of pairs which vanishes on the tree is the field of its numbers**
    nb_pf   the numbers of pf B are B
    plane   **the plane parts of the moved configuration: with the motion 2 v = r⁻² pf x the numbers are x + (those of r² Im y)**, so its curl form is the
            gauge-fixed form at a shifted point
  The axis part, where only one component of the pair is there, is not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeAll
import ym.BoxNear

namespace FreeLnk

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll
open PivFun (su)
open ModeSum (su_ext)
open RootLow (cj)
open CurlPiv (cj_1 cj_2)
open TorCurl (pm pa pc n2 bb)
open BoxAt (pv)
open BoxPlq (mk Aw)
open TwistGap (H4 V3)

theorem mk_pv {Z : Type} (f : Sum Z Z → Q) : ∀ x, mk (pv f) x = f x
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem mk_ex {Z : Type} (g h : Z → Q × Q) (e : ∀ z, g z = h z) : ∀ x, mk g x = mk h x
  | Sum.inl z => congrArg Prod.fst (e z)
  | Sum.inr z => congrArg Prod.snd (e z)

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one)

include hs o in
/-- the curl form needs the first n fields -/
theorem cb_x (n : Nat) (A B : Nat → X → Q) (h : ∀ i, i < n → ∀ x, A i x = B i x) : cB (s := s) U n A = cB (s := s) U n B := by
  unfold cB
  refine congrArg (ratR.mul hf) (su_ext n _ _ (fun i hi => su_ext n _ _ (fun j hj => hs.ex _ _ (fun x => ?_))))
  rw [CurlPiv.cu_e U R o n A B h i j hi hj x]
end

variable {i j : Nat} (T : Trs i j)

/-- the sites -/
abbrev Bx (i j : Nat) := Pt i × (Pt j × (Pt j × Pt j))

/-- **the links of the tree** -/
def Tz (d : Nat) (z : Bx i j) : Prop := ∃ k, k < T.v ∧ (T.g k).1 = d ∧ T.κ (T.g k).2 = z

/-- the field of the numbers off the tree -/
def fB (B : Nat → Q) : Nat → Sum (Bx i j) (Bx i j) → Q := Bf (T.v + T.v) (Kr' T.v T.κ') (fun d y => T.σ ((2 + (T.v + T.v)) * d + y)) B

/-- the pairs of the numbers -/
def pf (B : Nat → Q) (a : Nat × Bx i j) : Q × Q := pv (fB T B a.1) a.2

/-- the numbers of the pairs -/
def nb (u : Nat × Bx i j → Q × Q) (l : Nat) : Q := mk (fun z => u (T.t1 (T.v + T.v + l), z)) (Kr T.v T.κ (T.t2 (T.v + T.v + l)))

/-- a number of the tree is a link of the tree -/
theorem in_t (d : Nat) (hd : d < 4) (x : Sum (Bx i j) (Bx i j)) (h : T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) < T.v + T.v) :
    ∃ z, Tz T d z ∧ (x = Sum.inl z ∨ x = Sum.inr z) := by
  have N := roots T.hN
  obtain ⟨e1, e2⟩ := T.hb.val d _ hd (N.1 x)
  generalize T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) = l at h e1 e2
  obtain ⟨f1, f2⟩ := T.ht l h
  have ex : Kr T.v T.κ (T.t2 l) = x := by rw [e2]; exact N.2.1 x
  have lt : ∀ k, k < T.v → (T.g k).2 < T.v + 1 := fun k hk => Nat.lt_trans (T.hg k hk).2.1 (Nat.succ_lt_succ hk)
  cases Nat.lt_or_ge l T.v with
  | inl q =>
    rw [g2_l _ _ _ q] at f1 f2
    refine ⟨T.κ (T.g l).2, ⟨l, q, f1.symm.trans e1, rfl⟩, Or.inl ?_⟩
    have c := N.2.1 (Sum.inl (T.κ (T.g l).2))
    have c' : Kr' T.v T.κ' (Sum.inl (T.κ (T.g l).2)) = a0 (T.g l).2 := congrArg a0 (T.hN.2.2.1 _ (lt l q))
    rw [c'] at c
    rw [← ex, f2]
    exact c
  | inr q =>
    have e : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
    generalize l - T.v = k at e
    subst e
    have hk : k < T.v := Nat.lt_of_add_lt_add_left h
    rw [g2_r] at f1 f2
    refine ⟨T.κ (T.g k).2, ⟨k, hk, f1.symm.trans e1, rfl⟩, Or.inr ?_⟩
    have c := N.2.1 (Sum.inr (T.κ (T.g k).2))
    have c' : Kr' T.v T.κ' (Sum.inr (T.κ (T.g k).2)) = b0 T.v (T.g k).2 := congrArg (b0 T.v) (T.hN.2.2.1 _ (lt k hk))
    rw [c'] at c
    rw [← ex, f2]
    exact c

/-- **a field which vanishes on the tree is the field of its numbers** -/
theorem back (u : Nat × Bx i j → Q × Q) (h : ∀ d z, Tz T d z → u (d, z) = (ratR.zero, ratR.zero)) (d : Nat) (hd : d < 4) (x : Sum (Bx i j) (Bx i j)) :
    fB T (nb T u) d x = mk (fun z => u (d, z)) x := by
  have N := roots T.hN
  show cj (T.v + T.v) (fun _ => ratR.zero) (nb T u) (T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)) = _
  obtain ⟨e1, e2⟩ := T.hb.val d _ hd (N.1 x)
  cases Nat.lt_or_ge (T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)) (T.v + T.v) with
  | inl q =>
    rw [cj_1 _ _ _ q]
    obtain ⟨z, h1, h2⟩ := in_t T d hd x q
    cases h2 with
    | inl e =>
      rw [e]
      show ratR.zero = (u (d, z)).1
      rw [h d z h1]
    | inr e =>
      rw [e]
      show ratR.zero = (u (d, z)).2
      rw [h d z h1]
  | inr q =>
    generalize T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) = l at q e1 e2 ⊢
    have e : T.v + T.v + (l - (T.v + T.v)) = l := LibNatSub.add_sub_of_le q
    generalize l - (T.v + T.v) = k at e
    subst e
    rw [cj_2]
    show mk (fun z => u (T.t1 (T.v + T.v + k), z)) (Kr T.v T.κ (T.t2 (T.v + T.v + k))) = _
    rw [e1, e2, N.2.1 x]

/-- the pairs of numbers vanish on the tree -/
theorem pf_0 (B : Nat → Q) (d : Nat) (z : Bx i j) (h : Tz T d z) : pf T B (d, z) = (ratR.zero, ratR.zero) := by
  obtain ⟨k, hk, h1, h2⟩ := h
  have N := roots T.hN
  have lt : (T.g k).2 < T.v + 1 := Nat.lt_trans (T.hg k hk).2.1 (Nat.succ_lt_succ hk)
  have kz : T.κ' z = (T.g k).2 := by rw [← h2]; exact T.hN.2.2.1 _ lt
  have key : ∀ l, l < T.v + T.v → ∀ y, T.t1 l = d → T.t2 l = y → T.σ ((2 + (T.v + T.v)) * d + y) = l := fun l hl y a b => by
    rw [← a, ← b]
    exact (T.hb.inv l (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _))).2.2
  have l1 : k < T.v + T.v := Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  have l2 : T.v + k < T.v + T.v := Nat.add_lt_add_left hk _
  apply Prod.ext
  · show cj (T.v + T.v) (fun _ => ratR.zero) B (T.σ ((2 + (T.v + T.v)) * d + a0 (T.κ' z))) = ratR.zero
    rw [key k l1 (a0 (T.κ' z)) (by rw [(T.ht k l1).1, g2_l _ _ _ hk]; exact h1) (by rw [(T.ht k l1).2, g2_l _ _ _ hk, kz])]
    exact cj_1 _ _ _ l1
  · show cj (T.v + T.v) (fun _ => ratR.zero) B (T.σ ((2 + (T.v + T.v)) * d + b0 T.v (T.κ' z))) = ratR.zero
    rw [key (T.v + k) l2 (b0 T.v (T.κ' z)) (by rw [(T.ht _ l2).1, g2_r]; exact h1) (by rw [(T.ht _ l2).2, g2_r, kz])]
    exact cj_1 _ _ _ l2

/-- the numbers of the pairs of B are B -/
theorem nb_pf (B : Nat → Q) (l : Nat) (hl : l < T.b) : nb T (pf T B) l = B l := by
  have N := roots T.hN
  obtain ⟨_, h2, h3⟩ := T.hb.inv (T.v + T.v + l) (Nat.add_lt_add_left hl _)
  show mk (pv (fB T B (T.t1 (T.v + T.v + l)))) (Kr T.v T.κ (T.t2 (T.v + T.v + l))) = B l
  rw [mk_pv]
  show cj (T.v + T.v) (fun _ => ratR.zero) B (T.σ ((2 + (T.v + T.v)) * T.t1 (T.v + T.v + l) + Kr' T.v T.κ' (Kr T.v T.κ (T.t2 (T.v + T.v + l))))) = B l
  rw [N.2.2.1 _ h2, h3]
  exact cj_2 _ _ _

/-- the form needs the numbers below b -/
theorem fB_x (B C : Nat → Q) (h : ∀ l, l < T.b → B l = C l) (d : Nat) (hd : d < 4) (x : Sum (Bx i j) (Bx i j)) : fB T B d x = fB T C d x := by
  have N := roots T.hN
  have lt := T.hb.lt d _ hd (N.1 x)
  show cj (T.v + T.v) (fun _ => ratR.zero) B (T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x)) = cj (T.v + T.v) (fun _ => ratR.zero) C (T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x))
  generalize T.σ ((2 + (T.v + T.v)) * d + Kr' T.v T.κ' x) = l at lt ⊢
  cases Nat.lt_or_ge l (T.v + T.v) with
  | inl q => rw [cj_1 _ _ _ q, cj_1 _ _ _ q]
  | inr q =>
    have e : T.v + T.v + (l - (T.v + T.v)) = l := LibNatSub.add_sub_of_le q
    generalize l - (T.v + T.v) = k at e
    subst e
    rw [cj_2, cj_2]
    exact h k (Nat.lt_of_add_lt_add_left lt)

/-! ## the plane parts of a moved configuration -/

/-- half of the inverse of r² times q -/
def hv (r q : Q × Q) : Q × Q := (ratR.mul hf (pm ratR (pc ratR (pm ratR r r)) q).1, ratR.mul hf (pm ratR (pc ratR (pm ratR r r)) q).2)

theorem two_hf (q : Q) : ratR.add (ratR.mul hf q) (ratR.mul hf q) = q := by
  refine Eq.trans (b := ratR.mul (ratR.add hf hf) q) (by lib_ring) ?_
  rw [hf_e]
  exact ratR.one_mul q

theorem inv2 (r q : Q × Q) (h : n2 ratR r = ratR.one) : pm ratR (pm ratR r r) (pm ratR (pc ratR (pm ratR r r)) q) = q := by
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := q
  have h' : ratR.add (ratR.mul a a) (ratR.mul b b) = ratR.one := h
  apply Prod.ext
  · refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul a a) (ratR.mul b b))) c) (by dsimp only [pm, pc]; lib_ring) ?_
    rw [h', ratR.one_mul]
    exact ratR.one_mul c
  · refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul a a) (ratR.mul b b))) d) (by dsimp only [pm, pc]; lib_ring) ?_
    rw [h', ratR.one_mul]
    exact ratR.one_mul d

theorem pm_pa (a b c : Q × Q) : pm ratR a (pa ratR b c) = pa ratR (pm ratR a b) (pm ratR a c) := by
  apply Prod.ext <;> (dsimp only [pm, pa]; lib_ring)

/-- the plane part of the motion -/
theorem bb_v (r q : Q × Q) (h : n2 ratR r = ratR.one) (v : V3 Q) (y : H4 Q) (e1 : v.x = (hv r q).1) (e2 : v.y = (hv r q).2) :
    pm ratR (pm ratR r r) (BoxNear.up ratR v y) = pa ratR q (pm ratR (pm ratR r r) (y.v.x, y.v.y)) := by
  have e : BoxNear.up ratR v y = pa ratR (pm ratR (pc ratR (pm ratR r r)) q) (y.v.x, y.v.y) := by
    apply Prod.ext
    · show ratR.add (ratR.add v.x v.x) y.v.x = ratR.add _ y.v.x
      rw [e1]
      exact congrArg (fun t => ratR.add t y.v.x) (two_hf _)
    · show ratR.add (ratR.add v.y v.y) y.v.y = ratR.add _ y.v.y
      rw [e2]
      exact congrArg (fun t => ratR.add t y.v.y) (two_hf _)
  rw [e, pm_pa, inv2 r q h]

/-- the shift of the plane numbers by the configuration y -/
def sy (r : Nat → Bx i j → Q × Q) (y : Nat × Bx i j → H4 Q) : Nat → Q := nb T (fun a => pm ratR (pm ratR (r a.1 a.2) (r a.1 a.2)) ((y a).v.x, (y a).v.y))

/-- **the plane parts of the moved configuration** -/
theorem plane (r : Nat → Bx i j → Q × Q) (hr : ∀ d z, n2 ratR (r d z) = ratR.one) (x : Nat → Q) (y : Nat × Bx i j → H4 Q) (y1 : ∀ d z, Tz T d z → (y (d, z)).v.x = ratR.zero ∧ (y (d, z)).v.y = ratR.zero)
    (v : Nat × Bx i j → V3 Q) (hv1 : ∀ a, (v a).x = (hv (r a.1 a.2) (pf T x a)).1) (hv2 : ∀ a, (v a).y = (hv (r a.1 a.2) (pf T x a)).2) (d : Nat) (hd : d < 4) (k : Sum (Bx i j) (Bx i j)) :
    Aw r (fun a => BoxNear.up ratR (v a) (y a)) d k = fB T (fun l => ratR.add (x l) (sy T r y l)) d k := by
  have e : ∀ a : Nat × Bx i j, bb ratR (fun a : Nat × Bx i j => r a.1 a.2) (fun a => BoxNear.up ratR (v a) (y a)) a =
      pa ratR (pf T x a) (pm ratR (pm ratR (r a.1 a.2) (r a.1 a.2)) ((y a).v.x, (y a).v.y)) := fun a => bb_v _ _ (hr a.1 a.2) _ _ (hv1 a) (hv2 a)
  have zp : ∀ t : Q × Q, pa ratR (ratR.zero, ratR.zero) (pm ratR t (ratR.zero, ratR.zero)) = (ratR.zero, ratR.zero) := fun t => by
    apply Prod.ext <;> (dsimp only [pa, pm]; lib_ring)
  have q := back T (fun a => pa ratR (pf T x a) (pm ratR (pm ratR (r a.1 a.2) (r a.1 a.2)) ((y a).v.x, (y a).v.y))) (fun d z h => by
    dsimp only
    rw [pf_0 T x d z h, (y1 d z h).1, (y1 d z h).2]
    exact zp _) d hd k
  refine (mk_ex _ _ (fun z => e (d, z)) k).trans (q.symm.trans (fB_x T _ _ (fun l hl => ?_) d hd k))
  have ad : ∀ (f g : Bx i j → Q × Q) (k : Sum (Bx i j) (Bx i j)), mk (fun z => pa ratR (f z) (g z)) k = ratR.add (mk f k) (mk g k) := fun f g k => by cases k <;> rfl
  exact (ad _ _ _).trans (congrArg (fun t => ratR.add t (sy T r y l)) (nb_pf T x l hl))

end FreeLnk
#print axioms FreeLnk.mk_pv
#print axioms FreeLnk.mk_ex
#print axioms FreeLnk.cb_x
#print axioms FreeLnk.in_t
#print axioms FreeLnk.back
#print axioms FreeLnk.pf_0
#print axioms FreeLnk.nb_pf
#print axioms FreeLnk.fB_x
#print axioms FreeLnk.two_hf
#print axioms FreeLnk.inv2
#print axioms FreeLnk.pm_pa
#print axioms FreeLnk.bb_v
#print axioms FreeLnk.plane
