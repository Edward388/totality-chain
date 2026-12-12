/-
  T209 (Lawvere–Mitchell), direction B, part 2. found/EtB2 — internal
  predicates in an ETCS model: a predicate on the points of A is internal
  when some χ : A → Ω tests it (χ ∘ x = true). Internal predicates are the
  ones cut out by monos, they are stable under substitution, and they are
  closed under equality of arrows, ∧, ¬ (Ω has exactly the two points true
  and false, classically), ∨, →, ∀ and ∃ over a factor of a product.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB1
import found.ClassicalPoint

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

def Int {A : E.Obj} (Q : E.Hom E.one A → Prop) : Prop :=
  ∃ χ : E.Hom A E.Ω, ∀ x, Q x ↔ E.comp χ x = E.tru

theorem bang_one : E.bang E.one = E.id E.one := one_pt E _

theorem tru_one {B : E.Obj} (t : E.Hom E.one B) : E.comp t (E.bang E.one) = t := by
  rw [bang_one, E.id_r]

theorem tru_bang_pt {X : E.Obj} (x : E.Hom E.one X) : E.comp (E.comp E.tru (E.bang X)) x = E.tru := by
  rw [← E.assoc, bang_comp, tru_one]

theorem int_resp {A : E.Obj} {Q Q' : E.Hom E.one A → Prop} (h : ∀ x, Q x ↔ Q' x) (hQ : Int E Q) : Int E Q' :=
  match hQ with
  | ⟨χ, hχ⟩ => ⟨χ, fun x => (h x).symm.trans (hχ x)⟩

/-- the points through a mono form an internal predicate -/
theorem int_of_mono {S A : E.Obj} (m : E.Hom S A) (hm : Mono E m) : Int E (fun x => ∃ y, E.comp m y = x) :=
  ⟨E.chi m hm, fun x => ⟨fun ⟨y, hy⟩ => by rw [← hy, E.assoc, E.chi_comm m hm]; exact tru_bang_pt E y,
    fun h => E.chi_pb m hm x (by rw [h, tru_one])⟩⟩

/-- an internal predicate is cut out by a mono -/
theorem mono_of_int {A : E.Obj} {Q : E.Hom E.one A → Prop} (hQ : Int E Q) :
    ∃ (S : E.Obj) (m : E.Hom S A), Mono E m ∧ ∀ x, Q x ↔ ∃ y, E.comp m y = x :=
  match hQ with
  | ⟨χ, hχ⟩ => ⟨_, E.eqm χ (E.comp E.tru (E.bang A)), fun f g e => E.eqm_mono _ _ f g e, fun x =>
    ⟨fun hx => E.eq_lift _ _ x (by rw [tru_bang_pt E x]; exact (hχ x).1 hx),
     fun ⟨y, hy⟩ => (hχ x).2 (by
        rw [← hy, E.assoc, E.eq_comm, ← E.assoc, ← E.assoc, bang_comp, tru_one])⟩⟩

/-- substitution -/
theorem int_pre {A B : E.Obj} {Q : E.Hom E.one B → Prop} (hQ : Int E Q) (f : E.Hom A B) :
    Int E (fun x => Q (E.comp f x)) :=
  match hQ with
  | ⟨χ, hχ⟩ => ⟨E.comp χ f, fun x => (hχ _).trans (by rw [E.assoc])⟩

/-- equality of two arrows at a point -/
theorem int_eq {A B : E.Obj} (f g : E.Hom A B) : Int E (fun x => E.comp f x = E.comp g x) :=
  int_resp E (fun x => ⟨fun ⟨y, hy⟩ => by rw [← hy, E.assoc, E.assoc, E.eq_comm],
      fun h => E.eq_lift f g x h⟩)
    (int_of_mono E (E.eqm f g) (fun a b e => E.eqm_mono f g a b e))

theorem mono_from_one {A : E.Obj} (a : E.Hom E.one A) : Mono E a := fun f g _ => (E.bang_u f).trans (E.bang_u g).symm

/-- equality with a fixed point -/
theorem int_is {A : E.Obj} (a : E.Hom E.one A) : Int E (fun x => x = a) :=
  int_resp E (fun x => ⟨fun ⟨y, hy⟩ => by rw [← hy, one_pt E y, E.id_r], fun h => ⟨E.id E.one, by rw [E.id_r, h]⟩⟩)
    (int_of_mono E a (mono_from_one E a))

/-! ## the two truth values -/

theorem ini_mono (A : E.Obj) : Mono E (E.ini A) := fun f g _ =>
  no_pt_eq E (fun p => zero_no_pt E (E.comp f p)) f g

def fls : E.Hom E.one E.Ω := E.chi (E.ini E.one) (ini_mono E E.one)

theorem fls_ne : E.fls = E.tru → False := fun h =>
  match E.chi_pb (E.ini E.one) (ini_mono E E.one) (E.id E.one)
      (by show E.comp (fls E) (E.id E.one) = _; rw [h, E.id_r, tru_one]) with
  | ⟨y, _⟩ => zero_no_pt E y

/-- a truth value other than true is false -/
theorem eq_fls {ω : E.Hom E.one E.Ω} (h : ω = E.tru → False) : ω = fls E :=
  E.chi_u (E.ini E.one) (ini_mono E E.one) ω (E.wp _ _ (fun p => (zero_no_pt E p).elim))
    (fun {X} x hx =>
      have nopt : E.Hom E.one X → False := fun p => h (by
        have e : E.comp (E.comp ω x) p = E.comp (E.comp E.tru (E.bang X)) p := by rw [hx]
        rw [tru_bang_pt, ← E.assoc, one_pt E (E.comp x p), E.id_r] at e
        exact e)
      E.chi_pb (E.ini E.one) (ini_mono E E.one) x (no_pt_eq E nopt _ _))

theorem const_pt {X B : E.Obj} (t : E.Hom E.one B) (x : E.Hom E.one X) : E.comp (E.comp t (E.bang X)) x = t := by
  rw [← E.assoc, bang_comp, tru_one]

/-- the test of a single point -/
theorem chi_pt {A : E.Obj} (a w : E.Hom E.one A) : E.comp (E.chi a (mono_from_one E a)) w = E.tru ↔ w = a :=
  ⟨fun h => match E.chi_pb a (mono_from_one E a) w (by rw [h, tru_one]) with
    | ⟨y, hy⟩ => by rw [← hy, one_pt E y, E.id_r],
   fun h => by rw [h, E.chi_comm a (mono_from_one E a), tru_one]⟩

/-- Ω has the two points true and false (classically) -/
theorem two_valued (K : CP.Classical') (ω : E.Hom E.one E.Ω) : ω = E.tru ∨ ω = fls E :=
  (K.lem (ω = E.tru)).elim .inl (fun h => .inr (eq_fls E h))

theorem int_and {A : E.Obj} {Q1 Q2 : E.Hom E.one A → Prop} (h1 : Int E Q1) (h2 : Int E Q2) :
    Int E (fun x => Q1 x ∧ Q2 x) :=
  match h1, h2 with
  | ⟨χ1, e1⟩, ⟨χ2, e2⟩ =>
    ⟨E.comp (E.chi (E.pair E.tru E.tru) (mono_from_one E _)) (E.pair χ1 χ2), fun x => by
      show Q1 x ∧ Q2 x ↔ _
      rw [← E.assoc, pair_comp]
      refine (Iff.trans (b := E.comp χ1 x = E.tru ∧ E.comp χ2 x = E.tru) ⟨fun ⟨a, b⟩ => ⟨(e1 x).1 a, (e2 x).1 b⟩, fun ⟨a, b⟩ => ⟨(e1 x).2 a, (e2 x).2 b⟩⟩ ?_)
      refine Iff.trans ?_ (chi_pt E _ _).symm
      exact ⟨fun ⟨a, b⟩ => by rw [a, b], fun h => ⟨by rw [← E.p1_pair (E.comp χ1 x) (E.comp χ2 x), h, E.p1_pair],
        by rw [← E.p2_pair (E.comp χ1 x) (E.comp χ2 x), h, E.p2_pair]⟩⟩⟩

theorem int_not {A : E.Obj} {Q : E.Hom E.one A → Prop} (h : Int E Q) : Int E (fun x => ¬ Q x) :=
  match h with
  | ⟨χ, e⟩ => ⟨E.comp (E.chi (fls E) (mono_from_one E _)) χ, fun x => by
      rw [← E.assoc]
      refine Iff.trans ?_ (chi_pt E _ _).symm
      exact ⟨fun hn => eq_fls E (fun ht => hn ((e x).2 ht)), fun hf hq => fls_ne E (hf.symm.trans ((e x).1 hq))⟩⟩

theorem int_true (A : E.Obj) : Int E (fun (_ : E.Hom E.one A) => True) :=
  ⟨E.comp E.tru (E.bang A), fun x => ⟨fun _ => const_pt E _ x, fun _ => trivial⟩⟩

theorem int_false (A : E.Obj) : Int E (fun (_ : E.Hom E.one A) => False) :=
  int_resp E (fun _ => ⟨fun h => h trivial, fun h => h.elim⟩) (int_not E (int_true E A))

theorem int_or (K : CP.Classical') {A : E.Obj} {Q1 Q2 : E.Hom E.one A → Prop} (h1 : Int E Q1) (h2 : Int E Q2) :
    Int E (fun x => Q1 x ∨ Q2 x) :=
  int_resp E (fun x => ⟨fun hn => (K.lem (Q1 x)).elim .inl (fun n1 => (K.lem (Q2 x)).elim .inr (fun n2 => (hn ⟨n1, n2⟩).elim)),
      fun ho ⟨n1, n2⟩ => ho.elim n1 n2⟩)
    (int_not E (int_and E (int_not E h1) (int_not E h2)))

theorem int_imp (K : CP.Classical') {A : E.Obj} {Q1 Q2 : E.Hom E.one A → Prop} (h1 : Int E Q1) (h2 : Int E Q2) :
    Int E (fun x => Q1 x → Q2 x) :=
  int_resp E (fun x => ⟨fun hn q1 => (K.lem (Q2 x)).elim (fun h => h) (fun n2 => (hn ⟨q1, n2⟩).elim),
      fun hi ⟨q1, n2⟩ => n2 (hi q1)⟩)
    (int_not E (int_and E h1 (int_not E h2)))

theorem int_iff (K : CP.Classical') {A : E.Obj} {Q1 Q2 : E.Hom E.one A → Prop} (h1 : Int E Q1) (h2 : Int E Q2) :
    Int E (fun x => Q1 x ↔ Q2 x) :=
  int_resp E (fun _ => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩) (int_and E (int_imp E K h1 h2) (int_imp E K h2 h1))

/-- a fixed proposition, classically -/
theorem int_const (K : CP.Classical') (A : E.Obj) (P : Prop) : Int E (fun (_ : E.Hom E.one A) => P) :=
  (K.lem P).elim (fun hp => int_resp E (fun _ => ⟨fun _ => hp, fun _ => trivial⟩) (int_true E A))
    (fun hn => int_resp E (fun _ => ⟨fun h => h.elim, fun h => (hn h).elim⟩) (int_false E A))

/-! ## quantifiers -/

/-- naturality of currying -/
theorem cur_nat {C C' A B : E.Obj} (χ : E.Hom (E.prod C A) B) (c : E.Hom C' C) :
    E.comp (E.cur χ) c = E.cur (E.comp χ (E.pair (E.comp c E.p1) E.p2)) := by
  apply E.cur_u
  have h1 : E.comp χ (E.pair (E.comp c E.p1) E.p2) =
      E.comp (E.comp E.ev (E.pair (E.comp (E.cur χ) E.p1) E.p2)) (E.pair (E.comp c E.p1) E.p2) := by rw [E.ev_cur]
  rw [h1, ← E.assoc E.ev, pair_comp, E.p2_pair, ← E.assoc (E.cur χ) E.p1, E.p1_pair, ← E.assoc (E.cur χ) c E.p1]

theorem cur_inj {C A B : E.Obj} {g g' : E.Hom (E.prod C A) B} (h : E.cur g = E.cur g') : g = g' := by
  rw [← E.ev_cur g, ← E.ev_cur g', h]

/-- the point ⟨c, a⟩ -/
theorem pt1 {A : E.Obj} (w : E.Hom E.one (E.prod E.one A)) : w = E.pair (E.id E.one) (E.comp E.p2 w) := by
  rw [← one_pt E (E.comp E.p1 w)]; exact E.pair_u w

theorem int_all {C A : E.Obj} {Q : E.Hom E.one (E.prod C A) → Prop} (h : Int E Q) :
    Int E (fun c => ∀ a, Q (E.pair c a)) :=
  match h with
  | ⟨χ, e⟩ =>
    int_resp E (fun c => by
      show E.comp (E.cur χ) c = E.comp (E.comp (E.cur (E.comp E.tru (E.bang (E.prod E.one A)))) (E.bang C)) c ↔ _
      rw [const_pt, cur_nat]
      have kw : ∀ a : E.Hom E.one A, E.comp (E.pair (E.comp c E.p1) E.p2) (E.pair (E.id E.one) a) = E.pair c a := fun a => by
        rw [pair_comp, ← E.assoc, E.p1_pair, E.p2_pair, E.id_r]
      exact ⟨fun hc a => (e (E.pair c a)).2 (by
          have e3 : E.comp (E.comp χ (E.pair (E.comp c E.p1) E.p2)) (E.pair (E.id E.one) a) =
              E.comp (E.comp E.tru (E.bang (E.prod E.one A))) (E.pair (E.id E.one) a) := by rw [cur_inj E hc]
          rw [← E.assoc, kw, const_pt] at e3
          exact e3),
        fun ha => congrArg E.cur (E.wp _ _ (fun w => by
          rw [pt1 E w, ← E.assoc, kw, const_pt]
          exact (e (E.pair c (E.comp E.p2 w))).1 (ha (E.comp E.p2 w))))⟩)
      (int_eq E (E.cur χ) (E.comp (E.cur (E.comp E.tru (E.bang (E.prod E.one A)))) (E.bang C)))

theorem int_ex (K : CP.Classical') {C A : E.Obj} {Q : E.Hom E.one (E.prod C A) → Prop} (h : Int E Q) :
    Int E (fun c => ∃ a, Q (E.pair c a)) :=
  int_resp E (fun c => ⟨fun hn => (K.lem (∃ a, Q (E.pair c a))).elim (fun h => h) (fun hne => (hn (fun a q => hne ⟨a, q⟩)).elim),
      fun ⟨a, q⟩ hall => hall a q⟩)
    (int_not E (int_all E (int_not E h)))

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.bang_one
#print axioms Found.ETB.ETCS.tru_one
#print axioms Found.ETB.ETCS.tru_bang_pt
#print axioms Found.ETB.ETCS.int_resp
#print axioms Found.ETB.ETCS.int_of_mono
#print axioms Found.ETB.ETCS.mono_of_int
#print axioms Found.ETB.ETCS.int_pre
#print axioms Found.ETB.ETCS.int_eq
#print axioms Found.ETB.ETCS.mono_from_one
#print axioms Found.ETB.ETCS.int_is
#print axioms Found.ETB.ETCS.ini_mono
#print axioms Found.ETB.ETCS.fls_ne
#print axioms Found.ETB.ETCS.eq_fls
#print axioms Found.ETB.ETCS.const_pt
#print axioms Found.ETB.ETCS.chi_pt
#print axioms Found.ETB.ETCS.two_valued
#print axioms Found.ETB.ETCS.int_and
#print axioms Found.ETB.ETCS.int_not
#print axioms Found.ETB.ETCS.int_true
#print axioms Found.ETB.ETCS.int_false
#print axioms Found.ETB.ETCS.int_or
#print axioms Found.ETB.ETCS.int_imp
#print axioms Found.ETB.ETCS.int_iff
#print axioms Found.ETB.ETCS.int_const
#print axioms Found.ETB.ETCS.cur_nat
#print axioms Found.ETB.ETCS.cur_inj
#print axioms Found.ETB.ETCS.pt1
#print axioms Found.ETB.ETCS.int_all
#print axioms Found.ETB.ETCS.int_ex
