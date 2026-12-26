/-
  ym/LinkGauge — T45, CL1-a3: the twisted SU(2) partition functions depend only on the class of the plaquette signs modulo coboundaries.
    tl_gauge    signs changed by any function of the links: the partition function does not change
    tl_cob      the same on the box of ym/TwistBox, for any function η(site, direction)
    move01      **the sheet of twisted plaquettes of the plane (0,1) can be moved by one step in direction 0**, with any other signs present
  Lean 4 core only, no axioms.
-/
import ym.LinkSign

namespace LinkGauge

open LibRat LibRing Open.YangMills Open.YangMillsC LinkSign TwistBox

theorem sg_bx : ∀ a b, sgB (bx a b) = ratR.mul (sgB a) (sgB b)
  | true, b => sg_not b
  | false, b => by
    show sgB b = ratR.mul ratR.one (sgB b)
    lib_ring

/-- the sign of a plaquette from signs of its links -/
def sE (ε : Nat → Bool) (q : Nat × Nat × Nat × Nat) : Q :=
  ratR.mul (ratR.mul (ratR.mul (sgB (ε q.1)) (sgB (ε q.2.1))) (sgB (ε q.2.2.1))) (sgB (ε q.2.2.2))

def flE (ε : Nat → Bool) (e : Q × Nat × Nat × Nat × Nat) : Q × Nat × Nat × Nat × Nat := (ratR.mul (sE ε e.2) e.1, e.2)

theorem map_ext {A B : Type} (f g : A → B) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    show f a :: l.map f = g a :: l.map g
    rw [h a (List.Mem.head _), map_ext f g l (fun b hb => h b (List.Mem.tail _ hb))]

theorem map_map' {A B C : Type} (f : A → B) (g : B → C) : ∀ l : List A, (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | a :: l => congrArg (List.cons (g (f a))) (map_map' f g l)

/-- ε restricted to the links below m -/
def trE (ε : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, a => bx (cond (ε m) (Nat.beq m a) false) (trE ε m a)

theorem beq_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := SMatLook.beq_f h

theorem trE_ge (ε : Nat → Bool) : ∀ m a, m ≤ a → trE ε m a = false
  | 0, _, _ => rfl
  | m + 1, a, h => by
    show bx (cond (ε m) (Nat.beq m a) false) (trE ε m a) = false
    rw [trE_ge ε m a (Nat.le_of_lt h), beq_ne m a (Nat.ne_of_lt h)]
    cases ε m <;> rfl

theorem trE_lt (ε : Nat → Bool) : ∀ m a, a < m → trE ε m a = ε a
  | 0, a, h => absurd h (Nat.not_lt_zero a)
  | m + 1, a, h => by
    show bx (cond (ε m) (Nat.beq m a) false) (trE ε m a) = ε a
    cases Nat.lt_or_ge a m with
    | inl g =>
      rw [trE_lt ε m a g, beq_ne m a (fun e => Nat.lt_irrefl a (by rw [e] at g; exact g))]
      cases ε m <;> rfl
    | inr g =>
      have e : m = a := Nat.le_antisymm g (Nat.le_of_lt_succ h)
      rw [trE_ge ε m a g, ← e, RevBlock.beq_rfl]
      cases ε m <;> rfl

theorem step (ε : Nat → Bool) (m : Nat) (k : Nat) (β : Q) (n : Nat) (hm : m < nL k) (L : List (Q × Nat × Nat × Nat × Nat)) :
    TL (L.map (flE (trE ε (m + 1)))) k β n = TL (L.map (flE (trE ε m))) k β n := by
  cases e : ε m with
  | false =>
    rw [map_ext (flE (trE ε (m + 1))) (flE (trE ε m)) L (fun a _ => by
      have q : ∀ x, trE ε (m + 1) x = trE ε m x := fun x => by
        show bx (cond (ε m) (Nat.beq m x) false) (trE ε m x) = _
        rw [e]
        rfl
      unfold flE sE
      rw [q, q, q, q])]
  | true =>
    rw [← tl_flip (L.map (flE (trE ε m))) k β n m hm, map_map']
    refine congrArg (fun l => TL l k β n) (map_ext _ _ L (fun a _ => ?_))
    have q : ∀ x, sgB (trE ε (m + 1) x) = ratR.mul (σl m x) (sgB (trE ε m x)) := fun x => by
      show sgB (bx (cond (ε m) (Nat.beq m x) false) (trE ε m x)) = _
      rw [e]
      exact sg_bx _ _
    refine congrArg (fun t => (t, a.2)) ?_
    show ratR.mul (ratR.mul (ratR.mul (ratR.mul (sgB (trE ε (m + 1) a.2.1)) (sgB (trE ε (m + 1) a.2.2.1))) (sgB (trE ε (m + 1) a.2.2.2.1))) (sgB (trE ε (m + 1) a.2.2.2.2))) a.1 =
      ratR.mul (ratR.mul (ratR.mul (ratR.mul (σl m a.2.1) (σl m a.2.2.1)) (σl m a.2.2.2.1)) (σl m a.2.2.2.2)) (ratR.mul (ratR.mul (ratR.mul (ratR.mul (sgB (trE ε m a.2.1)) (sgB (trE ε m a.2.2.1))) (sgB (trE ε m a.2.2.2.1))) (sgB (trE ε m a.2.2.2.2))) a.1)
    rw [q, q, q, q]
    generalize σl m a.2.1 = x1
    generalize σl m a.2.2.1 = x2
    generalize σl m a.2.2.2.1 = x3
    generalize σl m a.2.2.2.2 = x4
    generalize sgB (trE ε m a.2.1) = y1
    generalize sgB (trE ε m a.2.2.1) = y2
    generalize sgB (trE ε m a.2.2.2.1) = y3
    generalize sgB (trE ε m a.2.2.2.2) = y4
    lib_ring

theorem steps (ε : Nat → Bool) (k : Nat) (β : Q) (n : Nat) (L : List (Q × Nat × Nat × Nat × Nat)) : ∀ m, m ≤ nL k →
    TL (L.map (flE (trE ε m))) k β n = TL L k β n
  | 0, _ => by
    refine congrArg (fun l => TL l k β n) ((map_ext _ (fun a => a) L (fun a _ => ?_)).trans ?_)
    · refine Eq.trans (congrArg (fun t => (t, a.2)) (?_ : _ = a.1)) rfl
      show ratR.mul (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ratR.one) a.1 = a.1
      lib_ring
    · clear β n
      induction L with
      | nil => rfl
      | cons a l ih => exact congrArg (List.cons a) ih
  | m + 1, h => (step ε m k β n h L).trans (steps ε k β n L m (Nat.le_of_lt h))

/-- **signs given by a function of the links can be removed** -/
theorem tl_gauge (ε : Nat → Bool) (k : Nat) (β : Q) (n : Nat) (L : List (Q × Nat × Nat × Nat × Nat))
    (hL : ∀ e, e ∈ L → e.2.1 < nL k ∧ e.2.2.1 < nL k ∧ e.2.2.2.1 < nL k ∧ e.2.2.2.2 < nL k) : TL (L.map (flE ε)) k β n = TL L k β n := by
  rw [← steps ε k β n L (nL k) (Nat.le_refl _)]
  refine congrArg (fun l => TL l k β n) (map_ext _ _ L (fun a ha => ?_))
  obtain ⟨h1, h2, h3, h4⟩ := hL a ha
  unfold flE sE
  rw [trE_lt ε _ _ h1, trE_lt ε _ _ h2, trE_lt ε _ _ h3, trE_lt ε _ _ h4]

/-! ## the box -/

/-- the plaquettes of the box with arbitrary signs -/
def plqS (s : St → Nat × Nat → Q) (k : Nat) : List (Q × Nat × Nat × Nat × Nat) :=
  fm (fun z => fm (fun p => [(s z p, idx k z p.1, idx k (up k z p.1) p.2, idx k (up k z p.2) p.1, idx k z p.2)]) pls) (sts k)

theorem plq_S (F : List (Nat × Nat)) (k : Nat) : plq F k = plqS (sg F) k := rfl

theorem plqS_lt (s : St → Nat × Nat → Q) (k : Nat) (e : Q × Nat × Nat × Nat × Nat) (h : e ∈ plqS s k) :
    e.2.1 < nL k ∧ e.2.2.1 < nL k ∧ e.2.2.2.1 < nL k ∧ e.2.2.2.2 < nL k := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, hp, h⟩ := mem_fm _ _ _ h
  have a := sts_in k z hz
  have b := pls_lt p hp
  cases h with
  | head => exact ⟨idx_lt k _ _ a b.1, idx_lt k _ _ (up_in k z a _) b.2, idx_lt k _ _ (up_in k z a _) b.1, idx_lt k _ _ a b.2⟩
  | tail _ h' => exact nomatch h'

theorem fm_ext {A B : Type} (f g : A → List B) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → fm f l = fm g l
  | [], _ => rfl
  | a :: l, h => by
    show f a ++ fm f l = g a ++ fm g l
    rw [h a (List.Mem.head _), fm_ext f g l (fun b hb => h b (List.Mem.tail _ hb))]

theorem map_app' {A B : Type} (g : A → B) : ∀ l m : List A, (l ++ m).map g = l.map g ++ m.map g
  | [], _ => rfl
  | a :: l, m => congrArg (List.cons (g a)) (map_app' g l m)

theorem map_fm {A B C : Type} (g : B → C) (f : A → List B) : ∀ l : List A, (fm f l).map g = fm (fun a => (f a).map g) l
  | [] => rfl
  | a :: l => by
    show (f a ++ fm f l).map g = (f a).map g ++ fm (fun a => (f a).map g) l
    rw [map_app', map_fm g f l]

/-- the signs only matter on the box -/
theorem plqS_ext (s s' : St → Nat × Nat → Q) (k : Nat) (h : ∀ z p, InB k z → p ∈ pls → s z p = s' z p) : plqS s k = plqS s' k :=
  fm_ext _ _ _ (fun z hz => fm_ext _ _ _ (fun p hp => by rw [h z p (sts_in k z hz) hp]))

/-- the site and the direction of a link number -/
def dc (k c : Nat) : St × Nat :=
  (((BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 c).1).1).1).1,
    (BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 c).1).1).1).2,
    (BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 c).1).1).2, (BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 c).1).2), (BoxMap.dm 4 c).2)

theorem dc_idx (k : Nat) (z : St) (μ : Nat) (h : InB k z) (hμ : μ < 4) : dc k (idx k z μ) = (z, μ) := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  have d4 : BoxMap.dm 4 (idx k (z0, z1, z2, z3) μ) = (((z0 * 2 ^ k + z1) * 2 ^ k + z2) * 2 ^ (k + 1) + z3, μ) := BoxMap.dm_eq 4 _ μ hμ
  have d3 : BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 (idx k (z0, z1, z2, z3) μ)).1 = ((z0 * 2 ^ k + z1) * 2 ^ k + z2, z3) := by
    rw [d4]
    exact BoxMap.dm_eq _ _ z3 h.2.2.2
  have d2 : BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 (idx k (z0, z1, z2, z3) μ)).1).1 = (z0 * 2 ^ k + z1, z2) := by
    rw [d3]
    exact BoxMap.dm_eq _ _ z2 h.2.2.1
  have d1 : BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ k) (BoxMap.dm (2 ^ (k + 1)) (BoxMap.dm 4 (idx k (z0, z1, z2, z3) μ)).1).1).1 = (z0, z1) := by
    rw [d2]
    exact BoxMap.dm_eq _ _ z1 h.2.1
  unfold dc
  rw [d1, d2, d3, d4]

/-- the coboundary of a function of (site, direction) -/
def cob (k : Nat) (η : St → Nat → Bool) (z : St) (p : Nat × Nat) : Bool :=
  bx (bx (bx (η z p.1) (η (up k z p.1) p.2)) (η (up k z p.2) p.1)) (η z p.2)

/-- **a coboundary does not change the partition function** -/
theorem tl_cob (k : Nat) (η : St → Nat → Bool) (s : St → Nat × Nat → Q) (β : Q) (n : Nat) :
    TL (plqS (fun z p => ratR.mul (sgB (cob k η z p)) (s z p)) k) k β n = TL (plqS s k) k β n := by
  rw [← tl_gauge (fun c => η (dc k c).1 (dc k c).2) k β n (plqS s k) (plqS_lt s k)]
  refine congrArg (fun l => TL l k β n) ?_
  unfold plqS
  rw [map_fm]
  refine fm_ext _ _ _ (fun z hz => ?_)
  rw [map_fm]
  refine fm_ext _ _ _ (fun p hp => ?_)
  have a := sts_in k z hz
  have b := pls_lt p hp
  refine congrArg (fun t => [(ratR.mul t (s z p), idx k z p.1, idx k (up k z p.1) p.2, idx k (up k z p.2) p.1, idx k z p.2)]) ?_
  show _ = ratR.mul (ratR.mul (ratR.mul (sgB (η (dc k (idx k z p.1)).1 (dc k (idx k z p.1)).2)) (sgB (η (dc k (idx k (up k z p.1) p.2)).1 (dc k (idx k (up k z p.1) p.2)).2)))
    (sgB (η (dc k (idx k (up k z p.2) p.1)).1 (dc k (idx k (up k z p.2) p.1)).2))) (sgB (η (dc k (idx k z p.2)).1 (dc k (idx k z p.2)).2))
  rw [dc_idx k z _ a b.1, dc_idx k _ _ (up_in k z a p.1) b.2, dc_idx k _ _ (up_in k z a p.2) b.1, dc_idx k z _ a b.2]
  unfold cob
  rw [sg_bx, sg_bx, sg_bx]

/-! ## moving the sheet of the plane (0,1) -/

theorem inc_inj (s c d : Nat) (e : inc s c = inc s d) : c = d := by
  unfold inc at e
  cases Nat.decEq (c + 1) s with
  | isTrue h1 =>
    cases Nat.decEq (d + 1) s with
    | isTrue h2 => exact Nat.succ.inj (h1.trans h2.symm)
    | isFalse h2 =>
      rw [ite_eq_left h1, ite_eq_right h2] at e
      exact Nat.noConfusion e
  | isFalse h1 =>
    cases Nat.decEq (d + 1) s with
    | isTrue h2 =>
      rw [ite_eq_right h1, ite_eq_left h2] at e
      exact Nat.noConfusion e
    | isFalse h2 =>
      rw [ite_eq_right h1, ite_eq_right h2] at e
      exact Nat.succ.inj e

theorem beq_inc (s c d : Nat) : Nat.beq (inc s c) (inc s d) = Nat.beq c d := by
  cases Nat.decEq c d with
  | isTrue h => rw [h, RevBlock.beq_rfl, RevBlock.beq_rfl]
  | isFalse h => rw [beq_ne _ _ h, beq_ne _ _ (fun e => h (inc_inj s c d e))]

/-- the sheet of the plane (0,1) at x_0 = a, x_1 = b -/
def sh01 (a b : Nat) (z : St) (p : Nat × Nat) : Bool := (Nat.beq p.1 0 && Nat.beq p.2 1) && (Nat.beq z.1 a && Nat.beq z.2.1 b)

/-- the links in direction 1 over x_0 = a, x_1 = b -/
def et (a b : Nat) (z : St) (μ : Nat) : Bool := Nat.beq μ 1 && (Nat.beq z.1 a && Nat.beq z.2.1 b)

theorem cob_et (k a b : Nat) (z : St) (p : Nat × Nat) (hp : p ∈ pls) :
    bx (cob k (et (inc (2 ^ k) a) b) z p) (sh01 a b z p) = sh01 (inc (2 ^ k) a) b z p := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  cases hp with
  | head =>
    show bx (bx (bx (bx false (Nat.beq (inc (2 ^ k) z0) (inc (2 ^ k) a) && Nat.beq z1 b)) false) (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b)) (Nat.beq z0 a && Nat.beq z1 b) =
      (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b)
    rw [beq_inc]
    generalize (Nat.beq z0 a && Nat.beq z1 b) = x
    generalize (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b) = y
    cases x <;> cases y <;> rfl
  | tail _ hp => cases hp with
    | head => rfl
    | tail _ hp => cases hp with
      | head => rfl
      | tail _ hp => cases hp with
        | head =>
          show bx (bx (bx (bx (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b) false) (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b)) false) false = false
          generalize (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b) = y
          cases y <;> rfl
        | tail _ hp => cases hp with
          | head =>
            show bx (bx (bx (bx (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b) false) (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b)) false) false = false
            generalize (Nat.beq z0 (inc (2 ^ k) a) && Nat.beq z1 b) = y
            cases y <;> rfl
          | tail _ hp => cases hp with
            | head => rfl
            | tail _ hp => exact nomatch hp

/-- **the sheet of the plane (0,1) moves by one step in direction 0** -/
theorem move01 (k a b : Nat) (s : St → Nat × Nat → Q) (β : Q) (n : Nat) :
    TL (plqS (fun z p => ratR.mul (sgB (sh01 (inc (2 ^ k) a) b z p)) (s z p)) k) k β n =
      TL (plqS (fun z p => ratR.mul (sgB (sh01 a b z p)) (s z p)) k) k β n := by
  rw [← tl_cob k (et (inc (2 ^ k) a) b) (fun z p => ratR.mul (sgB (sh01 a b z p)) (s z p)) β n]
  refine congrArg (fun l => TL l k β n) (plqS_ext _ _ k (fun z p _ hp => ?_))
  show ratR.mul (sgB (sh01 (inc (2 ^ k) a) b z p)) (s z p) = ratR.mul (sgB _) (ratR.mul (sgB _) (s z p))
  rw [← cob_et k a b z p hp, sg_bx]
  generalize sgB (cob k (et (inc (2 ^ k) a) b) z p) = x
  generalize sgB (sh01 a b z p) = y
  generalize s z p = w
  lib_ring

end LinkGauge

#print axioms LinkGauge.tl_gauge
#print axioms LinkGauge.dc_idx
#print axioms LinkGauge.tl_cob
#print axioms LinkGauge.cob_et
#print axioms LinkGauge.move01
