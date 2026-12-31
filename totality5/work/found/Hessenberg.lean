/-
  T106 (b), slice N3c(iv)(b,c). found/Hessenberg — in the classical point,
  every type ν with an injection ℕ → ν satisfies ν × ν ↪ ν.
  Zorn (preorder form, found/Zorn) on partial codings: a set A ⊇ e(ℕ) with an
  injective, total, functional relation G : A × A → A extending the Cantor
  pairing on e(ℕ).  For a maximal coding, A cannot inject into its
  complement (otherwise the coding extends to A plus a disjoint copy B of A,
  coding the new pairs into B through G and three tags), so the complement
  injects into A, whence ν ↪ A and ν × ν ↪ A × A ↪ A ↪ ν.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Zorn
import found.CountUnion

namespace Found

namespace Hess

open CP WO Card ZL CU

variable (K : Classical') {ν : Type} (e : Nat → ν) (he : Inj e)

structure Obj where
  A : ν → Prop
  G : ν → ν → ν → Prop
  base : ∀ n, A (e n)
  baseG : ∀ x y, G (e x) (e y) (e (RM.pair x y))
  fn : ∀ a b c c', G a b c → G a b c' → c = c'
  tot : ∀ a b, A a → A b → ∃ c, G a b c
  dom : ∀ a b c, G a b c → A a ∧ A b ∧ A c
  inj : ∀ a b a' b' c, G a b c → G a' b' c → a = a' ∧ b = b'

variable {e}

def Le (x y : Obj e) : Prop := (∀ v, x.A v → y.A v) ∧ (∀ a b c, x.G a b c → y.G a b c)

theorem le_refl (x : Obj e) : Le x x := ⟨fun _ h => h, fun _ _ _ h => h⟩
theorem le_trans {x y z : Obj e} (h1 : Le x y) (h2 : Le y z) : Le x z :=
  ⟨fun v h => h2.1 v (h1.1 v h), fun a b c h => h2.2 a b c (h1.2 a b c h)⟩

include he in
/-- the base coding: Cantor pairing on e(ℕ) -/
def base : Obj e where
  A v := ∃ n, v = e n
  G a b c := ∃ x y, a = e x ∧ b = e y ∧ c = e (RM.pair x y)
  base n := ⟨n, rfl⟩
  baseG x y := ⟨x, y, rfl, rfl, rfl⟩
  fn a b c c' := fun ⟨x, y, ha, hb, hc⟩ ⟨x', y', ha', hb', hc'⟩ => by
    have hx : x = x' := he _ _ (ha.symm.trans ha')
    have hy : y = y' := he _ _ (hb.symm.trans hb')
    rw [hc, hc', hx, hy]
  tot a b := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨e (RM.pair x y), x, y, hx, hy, rfl⟩
  dom a b c := fun ⟨x, y, ha, hb, hc⟩ => ⟨⟨x, ha⟩, ⟨y, hb⟩, ⟨_, hc⟩⟩
  inj a b a' b' c := fun ⟨x, y, ha, hb, hc⟩ ⟨x', y', ha', hb', hc'⟩ => by
    have hp := pair_inj (he _ _ (hc.symm.trans hc'))
    rw [ha, hb, ha', hb', hp.1, hp.2]
    exact ⟨rfl, rfl⟩

theorem base_le (x : Obj e) : Le (base he) x :=
  ⟨fun _ ⟨n, h⟩ => h ▸ x.base n, fun _ _ _ ⟨a, b, ha, hb, hc⟩ => by rw [ha, hb, hc]; exact x.baseG a b⟩

section Union
variable (C : Obj e → Prop) (hC : Chain Le C)

def Wit (o : Obj e) : Prop := C o ∨ o = base he

include hC in
theorem common {o1 o2 : Obj e} (h1 : Wit he C o1) (h2 : Wit he C o2) :
    ∃ o, Wit he C o ∧ Le o1 o ∧ Le o2 o := by
  rcases h1 with c1 | e1
  · rcases h2 with c2 | e2
    · rcases hC o1 o2 c1 c2 with l | l
      · exact ⟨o2, Or.inl c2, l, le_refl _⟩
      · exact ⟨o1, Or.inl c1, le_refl _, l⟩
    · exact ⟨o1, Or.inl c1, le_refl _, e2 ▸ base_le he o1⟩
  · exact ⟨o2, h2, e1 ▸ base_le he o2, le_refl _⟩

include hC in
/-- the union of a chain (together with the base) is a coding -/
def union : Obj e where
  A v := ∃ o, Wit he C o ∧ o.A v
  G a b c := ∃ o, Wit he C o ∧ o.G a b c
  base n := ⟨base he, Or.inr rfl, (base he).base n⟩
  baseG x y := ⟨base he, Or.inr rfl, (base he).baseG x y⟩
  fn a b c c' := fun ⟨_, w1, g1⟩ ⟨_, w2, g2⟩ => match common he C hC w1 w2 with
    | ⟨o, _, l1, l2⟩ => o.fn a b c c' (l1.2 _ _ _ g1) (l2.2 _ _ _ g2)
  tot a b := fun ⟨_, w1, a1⟩ ⟨_, w2, b2⟩ => match common he C hC w1 w2 with
    | ⟨o, w, l1, l2⟩ => match o.tot a b (l1.1 a a1) (l2.1 b b2) with
      | ⟨c, hc⟩ => ⟨c, o, w, hc⟩
  dom a b c := fun ⟨o, w, g⟩ => match o.dom a b c g with
    | ⟨ha, hb, hc⟩ => ⟨⟨o, w, ha⟩, ⟨o, w, hb⟩, ⟨o, w, hc⟩⟩
  inj a b a' b' c := fun ⟨_, w1, g1⟩ ⟨_, w2, g2⟩ => match common he C hC w1 w2 with
    | ⟨o, _, l1, l2⟩ => o.inj a b a' b' c (l1.2 _ _ _ g1) (l2.2 _ _ _ g2)

theorem union_ub (o : Obj e) (ho : C o) : Le o (union he C hC) :=
  ⟨fun _ h => ⟨o, Or.inl ho, h⟩, fun _ _ _ h => ⟨o, Or.inl ho, h⟩⟩

end Union

include K he in
/-- a maximal coding exists (Zorn) -/
theorem maximal : ∃ m : Obj e, ∀ y, Le m y → Le y m :=
  zorn_pre K Le le_refl (fun h1 h2 => le_trans h1 h2) (fun C hC => ⟨union he C hC, union_ub he C hC⟩)

/-! ## the extension step and the conclusion -/

def tagE (e : Nat → ν) : Bool → Bool → ν
  | false, false => e 0
  | false, true => e 0
  | true, false => e 1
  | true, true => e 2

include he in
theorem tagE_inj : (t1 t2 t1' t2' : Bool) → ¬ (t1 = false ∧ t2 = false) → ¬ (t1' = false ∧ t2' = false) →
    tagE e t1 t2 = tagE e t1' t2' → t1 = t1' ∧ t2 = t2'
  | false, false, _, _, h, _, _ => (h ⟨rfl, rfl⟩).elim
  | _, _, false, false, _, h, _ => (h ⟨rfl, rfl⟩).elim
  | false, true, false, true, _, _, _ => ⟨rfl, rfl⟩
  | false, true, true, false, _, _, x => Nat.noConfusion (he _ _ x)
  | false, true, true, true, _, _, x => Nat.noConfusion (he _ _ x)
  | true, false, false, true, _, _, x => Nat.noConfusion (he _ _ x)
  | true, false, true, false, _, _, _ => ⟨rfl, rfl⟩
  | true, false, true, true, _, _, x => Nat.noConfusion (Nat.succ.inj (he _ _ x))
  | true, true, false, true, _, _, x => Nat.noConfusion (he _ _ x)
  | true, true, true, false, _, _, x => Nat.noConfusion (Nat.succ.inj (he _ _ x))
  | true, true, true, true, _, _, _ => ⟨rfl, rfl⟩

section Ext
variable (m : Obj e) (h : {x // m.A x} → {x // ¬ m.A x}) (hh : Inj h)

def Bs (v : ν) : Prop := ∃ a : {x // m.A x}, (h a).val = v
def A' (v : ν) : Prop := m.A v ∨ Bs m h v

def R (p : ν) (t : Bool) (a : {x // m.A x}) : Prop := (t = false ∧ a.val = p) ∨ (t = true ∧ (h a).val = p)

def NewSpec (p q r : ν) : Prop :=
  ∃ tp ap tq aq inner outer, R m h p tp ap ∧ R m h q tq aq ∧ m.G ap.val aq.val inner ∧
    m.G (tagE e tp tq) inner outer ∧ ∃ ho : m.A outer, r = (h ⟨outer, ho⟩).val

include hh in
theorem R_unique {p : ν} {t t' : Bool} {a a' : {x // m.A x}} (r1 : R m h p t a) (r2 : R m h p t' a') :
    t = t' ∧ a = a' := by
  rcases r1 with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;> rcases r2 with ⟨t2, e2⟩ | ⟨t2, e2⟩
  · subst t1 t2; exact ⟨rfl, Subtype.ext (e1.trans e2.symm)⟩
  · exact ((h a').property (e2 ▸ e1 ▸ a.property)).elim
  · exact ((h a).property (e1 ▸ e2 ▸ a'.property)).elim
  · subst t1 t2; exact ⟨rfl, hh _ _ (Subtype.ext (e1.trans e2.symm))⟩

theorem R_same {p p' : ν} {t : Bool} {a : {x // m.A x}} (r1 : R m h p t a) (r2 : R m h p' t a) : p = p' := by
  rcases r1 with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;> rcases r2 with ⟨t2, e2⟩ | ⟨t2, e2⟩
  · exact e1.symm.trans e2
  · rw [t1] at t2; exact Bool.noConfusion t2
  · rw [t1] at t2; exact Bool.noConfusion t2
  · exact e1.symm.trans e2

theorem R_ex (p : ν) (hp : A' m h p) : ∃ t a, R m h p t a :=
  hp.elim (fun ha => ⟨false, ⟨p, ha⟩, Or.inl ⟨rfl, rfl⟩⟩) (fun ⟨a, ha⟩ => ⟨true, a, Or.inr ⟨rfl, ha⟩⟩)

theorem R_false {p : ν} {a : {x // m.A x}} (r : R m h p false a) : m.A p :=
  r.elim (fun ⟨_, e⟩ => e ▸ a.property) (fun ⟨t, _⟩ => Bool.noConfusion t)

include K hh he in
/-- the extended coding on A ∪ B -/
def ext : Obj e where
  A := A' m h
  G p q r := m.G p q r ∨ (A' m h p ∧ A' m h q ∧ ¬ (m.A p ∧ m.A q) ∧ NewSpec m h p q r)
  base n := Or.inl (m.base n)
  baseG x y := Or.inl (m.baseG x y)
  fn p q r r' := fun g1 g2 => by
    rcases g1 with o1 | ⟨_, _, n1, s1⟩ <;> rcases g2 with o2 | ⟨_, _, n2, s2⟩
    · exact m.fn p q r r' o1 o2
    · exact (n2 ⟨(m.dom p q r o1).1, (m.dom p q r o1).2.1⟩).elim
    · exact (n1 ⟨(m.dom p q r' o2).1, (m.dom p q r' o2).2.1⟩).elim
    · match s1, s2 with
      | ⟨tp, ap, tq, aq, i1, o1, rp, rq, gi, go, ho, er⟩, ⟨tp', ap', tq', aq', i2, o2, rp', rq', gi', go', ho', er'⟩ =>
        have u1 := R_unique m h hh rp rp'
        have u2 := R_unique m h hh rq rq'
        have t1 := u1.1
        have t2 := u2.1
        subst t1 t2
        rw [u1.2, u2.2] at gi
        have ei : i1 = i2 := m.fn _ _ _ _ gi gi'
        subst ei
        have eo : o1 = o2 := m.fn _ _ _ _ go go'
        subst eo
        rw [er, er']
  tot p q := fun hp hq => by
    rcases K.lem (m.A p ∧ m.A q) with both | nb
    · match m.tot p q both.1 both.2 with
      | ⟨c, hc⟩ => exact ⟨c, Or.inl hc⟩
    · match R_ex m h p hp, R_ex m h q hq with
      | ⟨tp, ap, rp⟩, ⟨tq, aq, rq⟩ =>
        match m.tot ap.val aq.val ap.property aq.property with
        | ⟨inner, gi⟩ =>
          have ht : m.A (tagE e tp tq) := by cases tp <;> cases tq <;> exact m.base _
          match m.tot _ inner ht (m.dom _ _ _ gi).2.2 with
          | ⟨outer, go⟩ => exact ⟨_, Or.inr ⟨hp, hq, nb, tp, ap, tq, aq, inner, outer, rp, rq, gi, go,
              (m.dom _ _ _ go).2.2, rfl⟩⟩
  dom p q r := fun g => by
    rcases g with o | ⟨hp, hq, _, sp⟩
    · have d := m.dom p q r o
      exact ⟨Or.inl d.1, Or.inl d.2.1, Or.inl d.2.2⟩
    · match sp with
      | ⟨_, _, _, _, _, outer, _, _, _, _, ho, er⟩ => exact ⟨hp, hq, Or.inr ⟨⟨outer, ho⟩, er.symm⟩⟩
  inj p q p' q' r := fun g1 g2 => by
    rcases g1 with o1 | ⟨_, _, n1, s1⟩ <;> rcases g2 with o2 | ⟨_, _, n2, s2⟩
    · exact m.inj p q p' q' r o1 o2
    · match s2 with
      | ⟨_, _, _, _, _, outer, _, _, _, _, ho, er⟩ =>
        exact ((h ⟨outer, ho⟩).property (er ▸ (m.dom _ _ _ o1).2.2)).elim
    · match s1 with
      | ⟨_, _, _, _, _, outer, _, _, _, _, ho, er⟩ =>
        exact ((h ⟨outer, ho⟩).property (er ▸ (m.dom _ _ _ o2).2.2)).elim
    · match s1, s2 with
      | ⟨tp, ap, tq, aq, i1, o1, rp, rq, gi, go, ho, er⟩, ⟨tp', ap', tq', aq', i2, o2, rp', rq', gi', go', ho', er'⟩ =>
        have eo : o1 = o2 := congrArg Subtype.val (hh _ _ (Subtype.ext (er.symm.trans er')))
        subst eo
        have it := m.inj _ _ _ _ _ go go'
        have nf : ∀ {x y tx ty ax ay}, R m h x tx ax → R m h y ty ay → ¬ (m.A x ∧ m.A y) →
            ¬ (tx = false ∧ ty = false) := fun {x y tx ty ax ay} rx ry n ⟨e1, e2⟩ =>
          n ⟨R_false m h (e1 ▸ rx), R_false m h (e2 ▸ ry)⟩
        have tt := tagE_inj he tp tq tp' tq' (nf rp rq n1) (nf rp' rq' n2) it.1
        have ii : i1 = i2 := it.2
        subst ii
        have aa := m.inj _ _ _ _ _ gi gi'
        have t1 := tt.1
        have t2 := tt.2
        subst t1 t2
        have ea : ap = ap' := Subtype.ext aa.1
        have eb : aq = aq' := Subtype.ext aa.2
        subst ea eb
        exact ⟨R_same m h rp rp', R_same m h rq rq'⟩


theorem ext_le : Le m (ext K he m h hh) := ⟨fun _ hv => Or.inl hv, fun _ _ _ g => Or.inl g⟩

end Ext

include K he in
/-- a maximal coding admits no injection of its domain into its complement -/
theorem no_into_compl (m : Obj e) (hm : ∀ y, Le m y → Le y m) :
    ¬ ∃ h : {x // m.A x} → {x // ¬ m.A x}, Inj h := fun ⟨h, hh⟩ =>
  let x0 : {x // m.A x} := ⟨e 0, m.base 0⟩
  (h x0).property ((hm _ (ext_le K he m h hh)).1 _ (Or.inr ⟨x0, rfl⟩))

section Final
variable (m : Obj e) (g : {x // ¬ m.A x} → {x // m.A x}) (hg : Inj g)

def Spec (v w : ν) : Prop :=
  (m.A v ∧ m.G (e 0) v w) ∨ (∃ hv : ¬ m.A v, m.G (e 1) (g ⟨v, hv⟩).val w)

include K in
theorem spec_ex (v : ν) : ∃ w, Spec m g v w :=
  (K.lem (m.A v)).elim
    (fun hv => match m.tot _ _ (m.base 0) hv with | ⟨w, hw⟩ => ⟨w, Or.inl ⟨hv, hw⟩⟩)
    (fun hv => match m.tot _ _ (m.base 1) (g ⟨v, hv⟩).property with
      | ⟨w, hw⟩ => ⟨w, Or.inr ⟨hv, hw⟩⟩)

def fA (v : ν) : ν := K.ch (Spec m g v) (spec_ex K m g v)

theorem fA_spec (v : ν) : Spec m g v (fA K m g v) := K.ch_spec (Spec m g v) (spec_ex K m g v)

theorem fA_mem (v : ν) : m.A (fA K m g v) :=
  (fA_spec K m g v).elim (fun ⟨_, hw⟩ => (m.dom _ _ _ hw).2.2) (fun ⟨_, hw⟩ => (m.dom _ _ _ hw).2.2)

include he hg in
theorem fA_inj : Inj (fA K m g) := fun v v' ev => by
  have s1 := fA_spec K m g v
  have s2 := fA_spec K m g v'
  rw [ev] at s1
  rcases s1 with ⟨_, w1⟩ | ⟨h1, w1⟩ <;> rcases s2 with ⟨_, w2⟩ | ⟨h2, w2⟩
  · exact (m.inj _ _ _ _ _ w1 w2).2
  · exact Nat.noConfusion (he _ _ (m.inj _ _ _ _ _ w1 w2).1)
  · exact Nat.noConfusion (he _ _ (m.inj _ _ _ _ _ w1 w2).1)
  · have hh := hg _ _ (Subtype.ext (m.inj _ _ _ _ _ w1 w2).2)
    exact congrArg Subtype.val hh

def code (p : ν × ν) : ν :=
  K.ch (m.G (fA K m g p.1) (fA K m g p.2)) (m.tot _ _ (fA_mem K m g p.1) (fA_mem K m g p.2))

include he hg in
theorem code_inj : Inj (code K m g) := fun p q e' => by
  have g1 := K.ch_spec (m.G (fA K m g p.1) (fA K m g p.2)) (m.tot _ _ (fA_mem K m g p.1) (fA_mem K m g p.2))
  have g2 := K.ch_spec (m.G (fA K m g q.1) (fA K m g q.2)) (m.tot _ _ (fA_mem K m g q.1) (fA_mem K m g q.2))
  have g1' : m.G (fA K m g p.1) (fA K m g p.2) (code K m g q) := e' ▸ g1
  have i := m.inj _ _ _ _ _ g1' g2
  have a1 := fA_inj K he m g hg _ _ i.1
  have a2 := fA_inj K he m g hg _ _ i.2
  cases p with
  | mk x y => cases q with
    | mk x' y' => cases a1; cases a2; rfl

end Final

include K he in
/-- Hessenberg: every type containing a copy of ℕ satisfies ν × ν ↪ ν -/
theorem hessenberg : ∃ F : ν × ν → ν, Inj F :=
  match maximal K he with
  | ⟨m, hm⟩ => match comparable K (α := {x // m.A x}) (β := {x // ¬ m.A x}) with
    | Or.inl hin => (no_into_compl K he m hm hin).elim
    | Or.inr ⟨g, hg⟩ => ⟨code K m g, code_inj K he m g hg⟩

end Hess

end Found
#print axioms Found.Hess.ext
#print axioms Found.Hess.no_into_compl
#print axioms Found.Hess.fA_inj
#print axioms Found.Hess.code_inj
#print axioms Found.Hess.hessenberg
#print axioms Found.Hess.le_refl
#print axioms Found.Hess.le_trans
#print axioms Found.Hess.base_le
#print axioms Found.Hess.common
#print axioms Found.Hess.union_ub
#print axioms Found.Hess.maximal
#print axioms Found.Hess.tagE_inj
#print axioms Found.Hess.R_unique
#print axioms Found.Hess.R_same
#print axioms Found.Hess.R_ex
#print axioms Found.Hess.R_false
#print axioms Found.Hess.ext_le
#print axioms Found.Hess.spec_ex
#print axioms Found.Hess.fA_spec
#print axioms Found.Hess.fA_mem
