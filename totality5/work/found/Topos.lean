/-
  T63. found/Topos — the subobject classifier and its Heyting algebra.

  * Heyting algebras (preorder form, equality = two-way ≤, no propext).
  * Ω = (Prop, ↔) is a setoid and a Heyting algebra; ∧, ∨, → are maps of setoids.
  * Sub(X) = respecting predicates on a setoid X: a Heyting algebra.
  * Ω classifies: the subsetoid {x | φ x} is the pullback of `true` along χ_φ
    (universal property, unique factorisation), χ is unique (two predicates
    with isomorphic subsetoids over X are equivalent), every mono m has a
    characteristic map χ_m whose pullback receives m by a map that is mono and
    surjective on classes; with a choice of preimages it is an isomorphism.
  * Power objects P X = X ⇒ Ω from the CCC of setoids.
  So setoids with Ω = (Prop, ↔) are a topos up to the unique-choice step for
  monos; for subobjects given by predicates no choice is needed.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: Ω = Prop (impredicative Prop, proof irrelevance), subtypes {x // φ x}.
-/
import found.CCC

namespace Found

universe u

/-! ## Heyting algebras -/

structure HA where
  car : Type u
  le : car → car → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  top : car
  bot : car
  meet : car → car → car
  join : car → car → car
  imp : car → car → car
  le_top : ∀ a, le a top
  bot_le : ∀ a, le bot a
  meet_l : ∀ a b, le (meet a b) a
  meet_r : ∀ a b, le (meet a b) b
  meet_univ : ∀ {a b c}, le c a → le c b → le c (meet a b)
  join_l : ∀ a b, le a (join a b)
  join_r : ∀ a b, le b (join a b)
  join_univ : ∀ {a b c}, le a c → le b c → le (join a b) c
  imp_adj : ∀ {a b c}, le (meet c a) b ↔ le c (imp a b)

namespace HA
variable (H : HA.{u})

def neg (a : H.car) : H.car := H.imp a H.bot

theorem mp (a b : H.car) : H.le (H.meet (H.imp a b) a) b :=
  H.imp_adj.mpr (H.le_refl _)

theorem meet_neg (a : H.car) : H.le (H.meet a (H.neg a)) H.bot :=
  H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.mp a H.bot)

theorem le_negneg (a : H.car) : H.le a (H.neg (H.neg a)) :=
  H.imp_adj.mp (H.meet_neg a)

theorem neg_antitone {a b : H.car} (h : H.le a b) : H.le (H.neg b) (H.neg a) :=
  H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_l _ _) (H.le_trans (H.meet_r _ _) h))
    (H.mp b H.bot))

theorem negnegneg (a : H.car) : H.le (H.neg (H.neg (H.neg a))) (H.neg a) :=
  H.neg_antitone (H.le_negneg a)

/-- modus ponens for ≤ : `a ≤ b ⇒ c` and `a ≤ b` give `a ≤ c` -/
theorem imp_elim {a b c : H.car} (h1 : H.le a (H.imp b c)) (h2 : H.le a b) : H.le a c :=
  H.le_trans (H.meet_univ h1 h2) (H.mp b c)

end HA

/-! ## Ω = (Prop, ↔) -/

def OmegaS : Setd.{0} := ⟨Prop, Iff, Iff.refl, Iff.symm, Iff.trans⟩

def OmegaHA : HA.{0} where
  car := Prop
  le p q := p → q
  le_refl _ h := h
  le_trans h k x := k (h x)
  top := True
  bot := False
  meet := And
  join := Or
  imp p q := p → q
  le_top _ _ := trivial
  bot_le _ h := h.elim
  meet_l _ _ h := h.1
  meet_r _ _ h := h.2
  meet_univ h k x := ⟨h x, k x⟩
  join_l _ _ h := Or.inl h
  join_r _ _ h := Or.inr h
  join_univ h k x := x.elim h k
  imp_adj := ⟨fun h c a => h ⟨c, a⟩, fun h x => h x.1 x.2⟩

def trueS : SHom (unitS.{0}) OmegaS := ⟨fun _ => True, fun _ => Iff.rfl⟩

def andS : SHom (prodS OmegaS OmegaS) OmegaS :=
  ⟨fun p => p.1 ∧ p.2, fun h => ⟨fun x => ⟨h.1.mp x.1, h.2.mp x.2⟩, fun x => ⟨h.1.mpr x.1, h.2.mpr x.2⟩⟩⟩

def orS : SHom (prodS OmegaS OmegaS) OmegaS :=
  ⟨fun p => p.1 ∨ p.2, fun h =>
    ⟨fun x => x.elim (fun a => Or.inl (h.1.mp a)) (fun b => Or.inr (h.2.mp b)),
     fun x => x.elim (fun a => Or.inl (h.1.mpr a)) (fun b => Or.inr (h.2.mpr b))⟩⟩

def impS : SHom (prodS OmegaS OmegaS) OmegaS :=
  ⟨fun p => p.1 → p.2, fun h => ⟨fun f a => h.2.mp (f (h.1.mpr a)), fun f a => h.2.mpr (f (h.1.mp a))⟩⟩

/-! ## Sub(X): respecting predicates -/

def Resp (X : Setd.{0}) (φ : X.car → Prop) : Prop := ∀ {x y}, X.eqv x y → φ x → φ y

structure Pred (X : Setd.{0}) where
  p : X.car → Prop
  resp : Resp X p

def SubHA (X : Setd.{0}) : HA.{0} where
  car := Pred X
  le φ ψ := ∀ x, φ.p x → ψ.p x
  le_refl _ _ h := h
  le_trans h k x a := k x (h x a)
  top := ⟨fun _ => True, fun _ _ => trivial⟩
  bot := ⟨fun _ => False, fun _ h => h⟩
  meet φ ψ := ⟨fun x => φ.p x ∧ ψ.p x, fun e h => ⟨φ.resp e h.1, ψ.resp e h.2⟩⟩
  join φ ψ := ⟨fun x => φ.p x ∨ ψ.p x,
    fun e h => h.elim (fun a => Or.inl (φ.resp e a)) (fun b => Or.inr (ψ.resp e b))⟩
  imp φ ψ := ⟨fun x => φ.p x → ψ.p x,
    fun e f a => ψ.resp e (f (φ.resp (X.symm e) a))⟩
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim
  meet_l _ _ _ h := h.1
  meet_r _ _ _ h := h.2
  meet_univ h k x a := ⟨h x a, k x a⟩
  join_l _ _ _ h := Or.inl h
  join_r _ _ _ h := Or.inr h
  join_univ h k x a := a.elim (h x) (k x)
  imp_adj := ⟨fun h x c a => h x ⟨c, a⟩, fun h x a => h x a.1 a.2⟩

/-! ## Ω classifies subsetoids -/

section Classify
variable {X : Setd.{0}}

def subS (X : Setd.{0}) (φ : X.car → Prop) : Setd.{0} where
  car := {x // φ x}
  eqv a b := X.eqv a.val b.val
  refl a := X.refl a.val
  symm h := X.symm h
  trans h k := X.trans h k

def incl (φ : X.car → Prop) : SHom (subS X φ) X := ⟨Subtype.val, fun h => h⟩

/-- the characteristic map of a respecting predicate -/
def chi (φ : Pred X) : SHom X OmegaS := ⟨φ.p, fun e => ⟨φ.resp e, φ.resp (X.symm e)⟩⟩

/-- the square commutes: χ ∘ incl = true ∘ ! -/
theorem chi_square (φ : Pred X) :
    SetdCat.heq (SetdCat.comp (incl φ.p) (chi φ))
      (SetdCat.comp (setdTerminal.bang (subS X φ.p)) trueS) :=
  fun a => ⟨fun _ => trivial, fun _ => a.property⟩

/-- the pullback: every map landing in φ factors through the subsetoid -/
def factor (φ : Pred X) {Z : Setd.{0}} (f : SHom Z X) (hf : ∀ z, φ.p (f.fn z)) :
    SHom Z (subS X φ.p) := ⟨fun z => ⟨f.fn z, hf z⟩, fun h => f.resp h⟩

theorem factor_comm (φ : Pred X) {Z : Setd.{0}} (f : SHom Z X) (hf : ∀ z, φ.p (f.fn z)) :
    SetdCat.heq (SetdCat.comp (factor φ f hf) (incl φ.p)) f := fun z => X.refl (f.fn z)

theorem factor_uniq (φ : Pred X) {Z : Setd.{0}} (f : SHom Z X) (hf : ∀ z, φ.p (f.fn z))
    (g : SHom Z (subS X φ.p)) (hg : SetdCat.heq (SetdCat.comp g (incl φ.p)) f) :
    SetdCat.heq g (factor φ f hf) := hg

/-- a map whose χ-image is true lands in φ (the pullback condition in Ω) -/
theorem lands_of_chi (φ : Pred X) {Z : Setd.{0}} (f : SHom Z X)
    (h : SetdCat.heq (SetdCat.comp f (chi φ)) (SetdCat.comp (setdTerminal.bang Z) trueS)) :
    ∀ z, φ.p (f.fn z) := fun z => (h z).mpr trivial

/-- uniqueness of χ: predicates with isomorphic subsetoids over X agree -/
theorem chi_unique (φ ψ : Pred X)
    (u : SHom (subS X φ.p) (subS X ψ.p))
    (hu : SetdCat.heq (SetdCat.comp u (incl ψ.p)) (incl φ.p))
    (w : SHom (subS X ψ.p) (subS X φ.p))
    (hw : SetdCat.heq (SetdCat.comp w (incl φ.p)) (incl ψ.p)) :
    ∀ x, φ.p x ↔ ψ.p x :=
  fun x => ⟨fun a => ψ.resp (hu ⟨x, a⟩) (u.fn ⟨x, a⟩).property,
            fun b => φ.resp (hw ⟨x, b⟩) (w.fn ⟨x, b⟩).property⟩

/-! ### monos -/

def Mono {A : Setd.{0}} (m : SHom A X) : Prop := ∀ a a', X.eqv (m.fn a) (m.fn a') → A.eqv a a'

/-- the image predicate of any map -/
def imageP {A : Setd.{0}} (m : SHom A X) : Pred X :=
  ⟨fun x => ∃ a, X.eqv (m.fn a) x, fun e ⟨a, h⟩ => ⟨a, X.trans h e⟩⟩

def compare {A : Setd.{0}} (m : SHom A X) : SHom A (subS X (imageP m).p) :=
  factor (imageP m) m (fun a => ⟨a, X.refl _⟩)

theorem compare_mono {A : Setd.{0}} (m : SHom A X) (hm : Mono m) :
    ∀ a a', (subS X (imageP m).p).eqv ((compare m).fn a) ((compare m).fn a') → A.eqv a a' :=
  fun a a' h => hm a a' h

theorem compare_surj {A : Setd.{0}} (m : SHom A X) :
    ∀ y : (subS X (imageP m).p).car, ∃ a, (subS X (imageP m).p).eqv ((compare m).fn a) y :=
  fun ⟨_, a, h⟩ => ⟨a, h⟩

/-- with a choice of preimages, the comparison of a mono is an isomorphism -/
theorem compare_iso {A : Setd.{0}} (m : SHom A X) (hm : Mono m)
    (s : (x : X.car) → (∃ a, X.eqv (m.fn a) x) → A.car)
    (hs : ∀ x h, X.eqv (m.fn (s x h)) x) :
    ∃ inv : SHom (subS X (imageP m).p) A,
      SetdCat.heq (SetdCat.comp (compare m) inv) (SetdCat.id A) ∧
      SetdCat.heq (SetdCat.comp inv (compare m)) (SetdCat.id _) :=
  ⟨⟨fun y => s y.val y.property,
    fun {y y'} e => hm _ _ (X.trans (hs y.val y.property) (X.trans e (X.symm (hs y'.val y'.property))))⟩,
   fun a => hm _ _ (hs (m.fn a) _),
   fun y => hs y.val y.property⟩

end Classify

/-! ## Power objects from the CCC: P X = X ⇒ Ω -/

def powerS (X : Setd.{0}) : Setd.{0} := expS X OmegaS

def memS (X : Setd.{0}) : SHom (prodS (powerS X) X) OmegaS := setdCCC.ev X OmegaS

/-- every relation `R ⊆ Z × X` (as a map to Ω) is named by a unique `Z → P X` -/
theorem power_beta {Z X : Setd.{0}} (R : SHom (prodS Z X) OmegaS) :
    SetdCat.heq (SetdCat.comp (setdCCC.times X (setdCCC.curry R)) (memS X)) R :=
  setdCCC.beta R

theorem power_uniq {Z X : Setd.{0}} (R : SHom (prodS Z X) OmegaS) (k : SHom Z (powerS X))
    (h : SetdCat.heq (SetdCat.comp (setdCCC.times X k) (memS X)) R) :
    SetdCat.heq k (setdCCC.curry R) := setdCCC.curry_uniq k R h

end Found

#print axioms Found.HA.mp
#print axioms Found.HA.meet_neg
#print axioms Found.HA.le_negneg
#print axioms Found.HA.neg_antitone
#print axioms Found.HA.negnegneg
#print axioms Found.HA.imp_elim
#print axioms Found.OmegaHA
#print axioms Found.andS
#print axioms Found.orS
#print axioms Found.impS
#print axioms Found.SubHA
#print axioms Found.chi_square
#print axioms Found.factor_comm
#print axioms Found.factor_uniq
#print axioms Found.lands_of_chi
#print axioms Found.chi_unique
#print axioms Found.compare_mono
#print axioms Found.compare_surj
#print axioms Found.compare_iso
#print axioms Found.power_beta
#print axioms Found.power_uniq
