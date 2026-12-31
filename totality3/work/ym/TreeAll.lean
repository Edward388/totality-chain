/-
  ym/TreeAll — T45, CL1-b3 (Band0, region of BandP, step 47m-15bv): one tree of a box for all twists, and the same in both components.
  ym/TreeLink gives a numbering of the links for each choice of the twists.  The plane part and the axis part of a moved configuration (ym/BoxNear) have different twists,
  and the links of a configuration which is 1 on a tree must be the ones left out in both, so the tree must not depend on the twist.
    Pn     every site but the root is reached from a site of smaller number by a step which has no twist, whatever the twists are
    sites  the sites of the box have a numbering with this property
    link   the numbering of the links with a given tree first, for a family of shifts
    all    **there are one numbering and one tree of the box for all twists; the tree in the doubled sites is the tree g of the sites, twice**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxAt
import ym.GaugeBox

namespace TreeAll

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge SiteForm LinkBox GaugeLow HalfOb RingForm RingMode AddRing BoxShift RingShift SiteOrd
open TreeLink (ext dm_u ad_c)
open NumSys (Nm' nj bas bas_e bas_n)
open PivFun (su)
open ModeSum (su_ext su_mul su_zero)
open BoxPiv (pick pick_t pick_f fin)
open RootLow (cj)
open BoxAt (pv u1 pm_u At nB tB' ns rs rn rr cn cr)

/-! ## the sites -/

/-- every site has a parent, whatever the twists are -/
def Pn {Y Ω : Type} (n : Nat) (nx : Nat → Y → Y) (rt : Ω → Nat → Y → Q × Q) (κ' : Y → Nat) (z0 : Y) : Prop :=
  ∀ x, x = z0 ∨ ∃ d z, d < n ∧ κ' z < κ' x ∧ nx d z = x ∧ ∀ ω, rt ω d z = u1

theorem ns_v (j : Nat) (x x' : Pt j) (h : sc j x' = some x) : ns j x' = x ∧ ∀ w, rs j w x' = u1 := by
  constructor
  · unfold ns
    rw [h]
    rfl
  · intro w
    unfold rs
    rw [h]
    rfl

theorem pn_r (j : Nat) : ∃ K K', Nm' (ps j) (nj j 1) K K' ∧ K' (p0 j) = 0 ∧ Pn 1 (rn j) (rr j) K' (p0 j) := by
  have u : Nm' (ps 0) 1 (fun _ => ()) (fun _ => 0) := ⟨fun _ => Nat.lt_succ_self 0, fun _ => rfl, fun i h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)).symm, fun f => by
    show f () = ratR.add (f ()) ratR.zero
    generalize f () = z
    lib_ring⟩
  obtain ⟨K, K', ⟨a1, a2, a3, a4⟩, b, _, d⟩ := order u () rfl j
  refine ⟨fun i => (K i).1, fun x => K' (x, ()), ⟨fun x => a1 _, fun x => congrArg Prod.fst (a2 (x, ())), a3, fun f => a4 (fun p => f p.1)⟩, b, fun x => ?_⟩
  cases pr_c j x with
  | inl h => exact Or.inl h.2
  | inr h =>
    obtain ⟨x', _, h2⟩ := h
    exact Or.inr ⟨0, x', Nat.lt_succ_self 0, d x x' () h2, ns_v j x x' h2⟩

theorem pn_c {Y Ω : Type} {t : (Y → Q) → Q} {V m : Nat} {κ : Nat → Y} {κ' : Y → Nat} {nx : Nat → Y → Y} {rt : Ω → Nat → Y → Q × Q} (n : Nm' t V κ κ') (z0 : Y) (h0 : κ' z0 = 0) (h : Pn m nx rt κ' z0) (j : Nat) :
    ∃ K K', Nm' (sp (ps j) t) (nj j V) K K' ∧ K' (p0 j, z0) = 0 ∧ Pn (Ω := (Q × Q) × Ω) (m + 1) (cn j nx) (fun ω => cr j ω.1 (rt ω.2)) K' (p0 j, z0) := by
  obtain ⟨K, K', a, b, o1, o2⟩ := order n z0 h0 j
  refine ⟨K, K', a, b, fun x => ?_⟩
  obtain ⟨x, y⟩ := x
  cases h y with
  | inr q =>
    obtain ⟨d, z, d1, d2, d3, d4⟩ := q
    exact Or.inr ⟨d + 1, (x, z), Nat.succ_lt_succ d1, o1 x y z d2, congrArg (fun y => (x, y)) d3, fun ω => d4 ω.2⟩
  | inl q =>
    cases pr_c j x with
    | inl p => exact Or.inl (by rw [p.2, q])
    | inr p =>
      obtain ⟨x', _, p2⟩ := p
      exact Or.inr ⟨0, (x', y), Nat.succ_pos m, o2 x x' y p2, congrArg (fun x => (x, y)) (ns_v j x x' p2).1, fun ω => (ns_v j x x' p2).2 ω.1⟩

/-- the twists of a box -/
abbrev Tw := (Q × Q) × (Q × Q) × (Q × Q) × (Q × Q)

/-- **the sites of the box** -/
theorem sites (i j : Nat) : ∃ v K K', v + 1 = nj i (nj j (nj j (nj j 1))) ∧ Nm' (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (v + 1) K K' ∧ K' (p0 i, (p0 j, (p0 j, p0 j))) = 0 ∧
    Pn 4 (nB i j) (fun ω : Tw => tB' i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2) K' (p0 i, (p0 j, (p0 j, p0 j))) := by
  obtain ⟨K1, K1', a1, b1, c1⟩ := pn_r j
  obtain ⟨K2, K2', a2, b2, c2⟩ := pn_c a1 _ b1 c1 j
  obtain ⟨K3, K3', a3, b3, c3⟩ := pn_c a2 _ b2 c2 j
  obtain ⟨K4, K4', a4, b4, c4⟩ := pn_c a3 _ b3 c3 i
  generalize nj i (nj j (nj j (nj j 1))) = V at a4 ⊢
  cases V with
  | zero => exact absurd (a4.1 (p0 i, (p0 j, (p0 j, p0 j)))) (Nat.not_lt_zero _)
  | succ v => exact ⟨v, _, _, rfl, a4, b4, c4⟩

/-! ## the links -/

section
variable {X Ω : Type} {s : (X → Q) → Q} (ω0 : Ω) (U : Ω → Nat → (X → Q) → X → Q) (n r a : Nat) (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ')
  (g : Nat → Nat × Nat) (hg : ∀ i, i < a → (g i).1 < n ∧ (g i).2 < r + i ∧ ∀ ω f, U ω (g i).1 f (κ (g i).2) = f (κ (r + i)))

include ω0 hN hg in
/-- **the tree links first** -/
theorem link (M : Nat) (hM : (r + a) * n = M) (ha : a ≤ M) : ∃ (σ t1 t2 : Nat → Nat) (p : Nat → Nat → Q), Nb n (r + a) M σ t1 t2 ∧ (∀ i, i < a → t1 i = (g i).1 ∧ t2 i = (g i).2) ∧
    (∀ ω φ i, i < a → dd' (U ω) r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j)))) ∧
    ∀ i, i < a → (∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.zero) ∨ ∃ q, q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.neg (φ q) := by
  subst hM
  obtain ⟨g', hg'⟩ := fin ((0, 0) : Nat × Nat) (fun k x => x.1 < n ∧ x.2 < r + a ∧ k = (r + a) * x.1 + x.2) ((r + a) * n) (fun k hk => by
    obtain ⟨i, y, c⟩ := split_n (r + a) n k hk
    exact ⟨(i, y), c⟩)
  have lt : ∀ i y, i < n → y < r + a → (r + a) * i + y < (r + a) * n := fun i y hi hy =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy ((r + a) * i)) (Nat.mul_le_mul_left (r + a) hi)
  have q2 : ∀ i, i < a → (g i).2 < r + a := fun i hi => Nat.lt_trans (hg i hi).2.1 (Nat.add_lt_add_left hi r)
  obtain ⟨t, t', h1, h2, h3⟩ := ext ((r + a) * n) (fun i => (r + a) * (g i).1 + (g i).2) a ha (fun i hi => lt _ _ (hg i hi).1 (q2 i hi)) (fun i j hi hj e => by
    obtain ⟨e1, e2⟩ := dm_u (r + a) _ _ _ _ (q2 i hi) (q2 j hj) e
    have c := (hg i hi).2.2 ω0 (fun x => bas (r + i) (κ' x))
    have c' := (hg j hj).2.2 ω0 (fun x => bas (r + i) (κ' x))
    rw [← e1, ← e2] at c'
    have c2 := c.symm.trans c'
    rw [hN.2.2.1 _ (Nat.add_lt_add_left hi r), hN.2.2.1 _ (Nat.add_lt_add_left hj r), bas_e] at c2
    cases Nat.decEq (r + j) (r + i) with
    | isTrue z => exact (ad_c _ _ _ z).symm
    | isFalse z =>
      rw [bas_n _ _ z] at c2
      exact absurd c2 HaarGenS.one_ne)
  have gu : ∀ i y, i < n → y < r + a → (g' ((r + a) * i + y)).1 = i ∧ (g' ((r + a) * i + y)).2 = y := fun i y hi hy => by
    obtain ⟨_, c2, c3⟩ := hg' _ (lt i y hi hy)
    obtain ⟨u1, u2⟩ := dm_u (r + a) _ _ _ _ hy c2 c3
    exact ⟨u1.symm, u2.symm⟩
  refine ⟨t', fun l => (g' (t l)).1, fun l => (g' (t l)).2, fun i j => pick ratR.zero (ratR.neg (bas ((g i).2 - r) j)) (Nat.decLt (g i).2 r), ⟨fun i y hi hy => (h2 _ (lt i y hi hy)).1, fun l hl => ?_, fun i y hi hy => ?_⟩, fun i hi => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := h1 l hl
    obtain ⟨d1, d2, d3⟩ := hg' (t l) c1
    exact ⟨d1, d2, (congrArg t' d3.symm).trans c2⟩
  · rw [(h2 _ (lt i y hi hy)).2]
    exact gu i y hi hy
  · dsimp only
    rw [h3 i hi]
    exact gu _ _ (hg i hi).1 (q2 i hi)
  · have key : ∀ i, i < a → ((g i).2 < r ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (pick ratR.zero (ratR.neg (bas ((g i).2 - r) j)) (Nat.decLt (g i).2 r)) (φ j)) = ratR.zero) ∨
        ∃ q, (g i).2 = r + q ∧ q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (pick ratR.zero (ratR.neg (bas ((g i).2 - r) j)) (Nat.decLt (g i).2 r)) (φ j)) = ratR.neg (φ q) := fun i hi => by
      obtain ⟨_, b, _⟩ := hg i hi
      generalize (g i).2 = m at b ⊢
      cases Nat.lt_or_ge m r with
      | inl l =>
        refine Or.inl ⟨l, fun φ => ?_⟩
        rw [su_ext i _ (fun _ => ratR.zero) (fun j _ => by
          rw [pick_t _ _ l]
          generalize φ j = z
          lib_ring), su_zero]
      | inr l =>
        have e : r + (m - r) = m := LibNatSub.add_sub_of_le l
        generalize hk : m - r = k at e
        have lk : k < i := by
          rw [← e] at b
          exact Nat.lt_of_add_lt_add_left b
        refine Or.inr ⟨k, e.symm, lk, fun φ => ?_⟩
        rw [su_ext i _ (fun j => ratR.mul (ratR.neg ratR.one) (ratR.mul (bas k j) (φ j))) (fun j _ => by
          rw [pick_f _ _ (Nat.not_lt_of_ge l)]
          generalize φ j = z
          generalize bas k j = z'
          lib_ring), su_mul, RootUp.bas_su i k lk φ]
        generalize φ k = z
        lib_ring
    refine ⟨fun ω φ i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨b1, _, b3⟩ := hg i hi
      obtain ⟨u1, u2⟩ := gu (g i).1 (g i).2 b1 (q2 i hi)
      have e : dd' (U ω) r κ κ' (fun l => (g' (t l)).1) (fun l => (g' (t l)).2) φ i = ratR.add (Pf r κ' φ (κ (r + i))) (ratR.neg (Pf r κ' φ (κ (g i).2))) := by
        unfold dd'
        dsimp only
        rw [h3 i hi, u1, u2]
        show ratR.add (U ω (g i).1 (Pf r κ' φ) (κ (g i).2)) (ratR.neg (Pf r κ' φ (κ (g i).2))) = _
        rw [b3]
      have f1 : Pf r κ' φ (κ (r + i)) = φ i := by
        show cj r (fun _ => ratR.zero) φ (κ' (κ (r + i))) = _
        rw [hN.2.2.1 _ (Nat.add_lt_add_left hi r)]
        exact (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _).trans (congrArg φ (PivCat.sb_ad r i))
      have f2 : Pf r κ' φ (κ (g i).2) = cj r (fun _ => ratR.zero) φ (g i).2 := by
        show cj r (fun _ => ratR.zero) φ (κ' (κ (g i).2)) = _
        rw [hN.2.2.1 _ (q2 i hi)]
      rw [e, f1, f2]
      cases key i hi with
      | inl c =>
        have f3 : cj r (fun _ => ratR.zero) φ (g i).2 = ratR.zero := pick_t _ _ c.1 _
        rw [f3]
        refine congrArg (ratR.add (φ i)) (Eq.trans ?_ (c.2 φ).symm)
        lib_ring
      | inr c =>
        obtain ⟨q, c1, _, c3⟩ := c
        have f3 : cj r (fun _ => ratR.zero) φ (g i).2 = φ q := by
          rw [c1]
          exact (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r q)) _).trans (congrArg φ (PivCat.sb_ad r q))
        rw [f3]
        exact congrArg (ratR.add (φ i)) (c3 φ).symm
    · cases key i hi with
      | inl c => exact Or.inl c.2
      | inr c =>
        obtain ⟨q, _, c2, c3⟩ := c
        exact Or.inr ⟨q, c2, c3⟩
end

/-! ## the doubled sites -/

/-- the tree in the two copies -/
def g2 (v : Nat) (g : Nat → Nat × Nat) (i : Nat) : Nat × Nat := pick ((g i).1, a0 (g i).2) ((g (i - v)).1, b0 v (g (i - v)).2) (Nat.decLt i v)

theorem g2_l (v : Nat) (g : Nat → Nat × Nat) (i : Nat) (h : i < v) : g2 v g i = ((g i).1, a0 (g i).2) := pick_t _ _ h _
theorem g2_r (v : Nat) (g : Nat → Nat × Nat) (i : Nat) : g2 v g (v + i) = ((g i).1, b0 v (g i).2) := by
  have e : g2 v g (v + i) = ((g (v + i - v)).1, b0 v (g (v + i - v)).2) := pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right v i)) _
  rw [e, PivCat.sb_ad]

theorem two {X Ω : Type} {s : (X → Q) → Q} {v : Nat} {κ : Nat → X} {κ' : X → Nat} (N : Nm' s (v + 1) κ κ') (nx : Nat → X → X) (rt : Ω → Nat → X → Q × Q) (U : Ω → Nat → (Sum X X → Q) → Sum X X → Q)
    (H : ∀ ω, At (U ω) nx (rt ω)) (g : Nat → Nat × Nat) (hg : ∀ k, k < v → (g k).1 < 4 ∧ (g k).2 < k + 1 ∧ nx (g k).1 (κ (g k).2) = κ (k + 1) ∧ ∀ ω, rt ω (g k).1 (κ (g k).2) = u1) (i : Nat) (hi : i < v + v) :
    (g2 v g i).1 < 4 ∧ (g2 v g i).2 < 2 + i ∧ ∀ ω f, U ω (g2 v g i).1 f (Kr v κ (g2 v g i).2) = f (Kr v κ (2 + i)) := by
  obtain ⟨_, k2, _, _⟩ := roots N
  have va : ∀ k, k < v → ∀ ω f, U ω (g k).1 f (Sum.inl (κ (g k).2)) = f (Sum.inl (κ (k + 1))) ∧ U ω (g k).1 f (Sum.inr (κ (g k).2)) = f (Sum.inr (κ (k + 1))) := fun k hk ω f => by
    obtain ⟨_, _, h3, h4⟩ := hg k hk
    have e := H ω (g k).1 f (κ (g k).2)
    rw [h4 ω, h3, pm_u] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have lt : ∀ k, k < v → (g k).2 < v + 1 := fun k hk => Nat.lt_trans (hg k hk).2.1 (Nat.succ_lt_succ hk)
  cases Nat.lt_or_ge i v with
  | inl l =>
    have c : Kr v κ (a0 (g i).2) = Sum.inl (κ (g i).2) := by
      have e := k2 (Sum.inl (κ (g i).2))
      have e' : Kr' v κ' (Sum.inl (κ (g i).2)) = a0 (g i).2 := congrArg a0 (N.2.2.1 _ (lt i l))
      rw [e'] at e
      exact e
    rw [g2_l v g i l, Nat.add_comm 2 i, kr_l i l]
    refine ⟨(hg i l).1, a0_lt _ (i + 1) (hg i l).2.1, fun ω f => ?_⟩
    dsimp only
    rw [c]
    exact (va i l ω f).1
  | inr l =>
    have e : v + (i - v) = i := LibNatSub.add_sub_of_le l
    generalize i - v = k at e
    subst e
    have hk : k < v := Nat.lt_of_add_lt_add_left hi
    have c : Kr v κ (b0 v (g k).2) = Sum.inr (κ (g k).2) := by
      have e := k2 (Sum.inr (κ (g k).2))
      have e' : Kr' v κ' (Sum.inr (κ (g k).2)) = b0 v (g k).2 := congrArg (b0 v) (N.2.2.1 _ (lt k hk))
      rw [e'] at e
      exact e
    rw [g2_r v g k, Nat.add_comm 2 (v + k), kr_r k]
    refine ⟨(hg k hk).1, b0_lt v _ (k + 1) (hg k hk).2.1, fun ω f => ?_⟩
    dsimp only
    rw [c]
    exact (va k hk ω f).2

/-- one tree of the box -/
structure Trs (i j : Nat) where
  v : Nat
  b : Nat
  κ : Nat → Pt i × (Pt j × (Pt j × Pt j))
  κ' : Pt i × (Pt j × (Pt j × Pt j)) → Nat
  g : Nat → Nat × Nat
  σ : Nat → Nat
  t1 : Nat → Nat
  t2 : Nat → Nat
  p : Nat → Nat → Q
  hv : v + 1 = nj i (nj j (nj j (nj j 1)))
  hN : Nm' (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (v + 1) κ κ'
  hg : ∀ k, k < v → (g k).1 < 4 ∧ (g k).2 < k + 1 ∧ nB i j (g k).1 (κ (g k).2) = κ (k + 1) ∧ ∀ ω : Tw, tB' i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2 (g k).1 (κ (g k).2) = u1
  hM : (2 + (v + v)) * 4 = (v + v) + b
  hb : Nb 4 (2 + (v + v)) ((v + v) + b) σ t1 t2
  ht : ∀ k, k < v + v → t1 k = (g2 v g k).1 ∧ t2 k = (g2 v g k).2
  hp : ∀ (ω : Tw) φ k, k < v + v → dd' (bU i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2) 2 (Kr v κ) (Kr' v κ') t1 t2 φ k = ratR.add (φ k) (su k (fun l => ratR.mul (p k l) (φ l)))
  hq : ∀ k, k < v + v → (∀ φ : Nat → Q, su k (fun l => ratR.mul (p k l) (φ l)) = ratR.zero) ∨ ∃ q, q < k ∧ ∀ φ : Nat → Q, su k (fun l => ratR.mul (p k l) (φ l)) = ratR.neg (φ q)

/-- **one tree for all twists** -/
theorem all (i j : Nat) : Nonempty (Trs i j) := by
  obtain ⟨v, κ, κ', e, N, h0, P⟩ := sites i j
  obtain ⟨g, hg⟩ := fin ((0, 0) : Nat × Nat) (fun k x => x.1 < 4 ∧ x.2 < k + 1 ∧ nB i j x.1 (κ x.2) = κ (k + 1) ∧ ∀ ω : Tw, tB' i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2 x.1 (κ x.2) = u1) v (fun k hk => by
    have ek := N.2.2.1 (k + 1) (Nat.succ_lt_succ hk)
    cases P (κ (k + 1)) with
    | inl q =>
      rw [q, h0] at ek
      exact Nat.noConfusion ek
    | inr q =>
      obtain ⟨d, z, d1, d2, d3, d4⟩ := q
      rw [ek] at d2
      refine ⟨(d, κ' z), d1, d2, ?_, fun ω => ?_⟩
      · dsimp only
        rw [N.2.1 z]
        exact d3
      · dsimp only
        rw [N.2.1 z]
        exact d4 ω)
  have m : (2 + (v + v)) * 4 = (v + v) + (8 + (v + v) * 3) := by lib_nat
  obtain ⟨σ, t1, t2, p, a1, a2, a3, a4⟩ := link (Ω := Tw) (u1, u1, u1, u1) (fun ω => bU i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2) 4 2 (v + v) (Kr v κ) (Kr' v κ') (roots N) (g2 v g)
    (two N (nB i j) (fun ω : Tw => tB' i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2) (fun ω => bU i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2) (fun ω => BoxAt.box i ω.1 j ω.2.1 ω.2.2.1 ω.2.2.2) g hg) _ m (Nat.le_add_right _ _)
  exact ⟨⟨v, _, κ, κ', g, σ, t1, t2, p, e, N, hg, m, a1, a2, a3, a4⟩⟩

/-- the tree in ym/GaugeBox -/
def Trs.T {i j : Nat} (T : Trs i j) (w0 w1 w2 w3 : Q × Q) : GaugeBox.Tree i j w0 w1 w2 w3 :=
  ⟨T.v, T.b, Kr T.v T.κ, Kr' T.v T.κ', T.σ, T.t1, T.t2, T.p, T.hv, T.hM, roots T.hN, T.hb, T.hp (w0, w1, w2, w3), T.hq⟩

end TreeAll
#print axioms TreeAll.ns_v
#print axioms TreeAll.pn_r
#print axioms TreeAll.pn_c
#print axioms TreeAll.sites
#print axioms TreeAll.link
#print axioms TreeAll.g2_l
#print axioms TreeAll.g2_r
#print axioms TreeAll.two
#print axioms TreeAll.all
