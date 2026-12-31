/-
  IdChain.lean
  One chain: id → diagonal → readings → triangles → adjunction →
  idempotent / sameness → functions → K, S → composition (last, as a
  branch) → relations → kernel → Yoneda step.

  Lean 4 core only. No imports. No axioms (see the #print axioms block
  at the end). Until Link 12 the only operation used is application.
-/

namespace IdChain

/-! ## Link 1: the identity -/

def idf {A : Type} (x : A) : A := x

theorem id_app {A : Type} (x : A) : idf x = x := rfl

/-! ## Link 2 (from 1): the diagonal -/

structure Pair (A B : Type) where
  fst : A
  snd : B

def diag {A : Type} (x : A) : Pair A A := Pair.mk x x

/-! ## Link 3 (from 2): the two readings -/

def p1 {A B : Type} (p : Pair A B) : A := p.fst
def p2 {A B : Type} (p : Pair A B) : B := p.snd

theorem p1_mk {A B : Type} (x : A) (y : B) : p1 (Pair.mk x y) = x := rfl
theorem p2_mk {A B : Type} (x : A) (y : B) : p2 (Pair.mk x y) = y := rfl

/-! ## Link 4 (from 2, 3): the first triangle -/

theorem tri1 {A : Type} (x : A) : p1 (diag x) = idf x := rfl
theorem tri1_right {A : Type} (x : A) : p2 (diag x) = idf x := rfl

/-! ## Link 5 (from 3): the second triangle and pairs -/

def e {A B : Type} (p : Pair A B) : Pair A B := Pair.mk (p1 p) (p2 p)

theorem e_idem {A B : Type} (p : Pair A B) : e (e p) = e p := rfl

/-- Every pair is fixed by `e`. -/
theorem e_fix {A B : Type} (p : Pair A B) : e p = p := rfl

/-- Extensionality of pairs, for every pair. -/
theorem pair_ext {A B : Type} (p : Pair A B) : p = Pair.mk (p1 p) (p2 p) := rfl

/-! ## Link 6 (from 4, 5): the adjunction (names only) -/

def eta1 {A : Type} : A → Pair A A := diag

/-- Triangle 1: make, then read. -/
theorem adj_tri1 {A : Type} (x : A) : p1 (eta1 x) = x := rfl

/-- Triangle 2: p ↦ (p, p) ↦ (π₁ p, π₂ p) = p. -/
theorem adj_tri2 {A B : Type} (p : Pair A B) :
    Pair.mk (p1 (p1 (eta1 p))) (p2 (p2 (eta1 p))) = p := rfl

/-! ## Link 7 (from 4): idempotent, sameness, swap -/

def e1 {A : Type} (p : Pair A A) : Pair A A := diag (p1 p)

theorem e1_idem {A : Type} (p : Pair A A) : e1 (e1 p) = e1 p := rfl

/-- Sameness: the pair `(x, y)` is fixed by `e1`. -/
abbrev E {A : Type} (x y : A) : Prop := e1 (Pair.mk x y) = Pair.mk x y

theorem E_refl {A : Type} (x : A) : E x x := Eq.refl (Pair.mk x x)

theorem E_to_eq {A : Type} {x y : A} (h : E x y) : x = y := congrArg p2 h

theorem E_of_eq {A : Type} {x y : A} (h : x = y) : E x y :=
  congrArg (fun t => Pair.mk x t) h

def sw {A B : Type} (p : Pair A B) : Pair B A := Pair.mk (p2 p) (p1 p)

theorem sw_sw {A B : Type} (p : Pair A B) : sw (sw p) = p := rfl
theorem sw_diag {A : Type} (x : A) : sw (diag x) = diag x := rfl

/-! ## Link 8 (from 7): transport, reversal, joining, application -/

/-- Transport: Q(y) = Q(π₂(x,y)) = Q(π₂(x,x)) = Q(x). -/
theorem transport {A : Type} {x y : A} (Q : A → Prop) (h : E x y) (q : Q y) : Q x :=
  Eq.mpr (congrArg (fun p => Q (p2 p)) h) q

theorem transport' {A : Type} {x y : A} (Q : A → Prop) (h : E x y) (q : Q x) : Q y :=
  Eq.mp (congrArg (fun p => Q (p2 p)) h) q

/-- The swap step of the reversal: σ(x,x) = σ(x,y). -/
theorem sw_step {A : Type} {x y : A} (h : E x y) : Pair.mk x x = Pair.mk y x :=
  congrArg sw h

theorem E_symm {A : Type} {x y : A} (h : E x y) : E y x :=
  transport (fun t => E y t) h (E_refl y)

theorem E_trans {A : Type} {x y z : A} (h1 : E x y) (h2 : E y z) : E x z :=
  transport (fun t => E t z) h1 h2

theorem E_app {A B : Type} (f : A → B) {x y : A} (h : E x y) : E (f x) (f y) :=
  transport' (fun t => E (f x) (f t)) h (E_refl (f x))

/-! ## Link 9 (from 6): one place held open -/

def unit2 {C A : Type} (c : C) (a : A) : Pair C A := Pair.mk c a

def ev {A B : Type} (p : Pair (A → B) A) : B := (p1 p) (p2 p)

/-- Triangle 1: ε(η(c), a) = (c, a). -/
theorem fn_tri1 {C A : Type} (c : C) (a : A) :
    ev (Pair.mk (unit2 c) a) = Pair.mk c a := rfl

/-- Triangle 2: (a ↦ ε(f, a)) = f. Extensionality of functions, for every function. -/
theorem fn_tri2 {A B : Type} (f : A → B) : (fun a => ev (Pair.mk f a)) = f := rfl

/-! ## Link 10 (from 9): the correspondence -/

def phi {C A B : Type} (k : Pair C A → B) (c : C) (a : A) : B := k (Pair.mk c a)
def psi {C A B : Type} (h : C → A → B) (p : Pair C A) : B := h (p1 p) (p2 p)

theorem psi_phi {C A B : Type} (k : Pair C A → B) : psi (phi k) = k := rfl
theorem phi_psi {C A B : Type} (h : C → A → B) : phi (psi h) = h := rfl

/-! ## Link 11 (from 2, 3, 9): K and S -/

/-- K: read the left place of η(x)(y). -/
def K {A B : Type} (x : A) (y : B) : A := p1 (unit2 x y)

/-- S: use x twice through the diagonal, then apply with ε. -/
def S {A B C : Type} (f : A → B → C) (g : A → B) (x : A) : C :=
  ev (Pair.mk (f (p1 (diag x))) (g (p2 (diag x))))

theorem K_app {A B : Type} (x : A) (y : B) : K x y = x := rfl

theorem S_app {A B C : Type} (f : A → B → C) (g : A → B) (x : A) :
    S f g x = f x (g x) := rfl

theorem SKK_app {A : Type} (x : A) :
    @S A (A → A) A (@K A (A → A)) (@K A A) x = idf x := rfl

theorem SKK {A : Type} :
    @S A (A → A) A (@K A (A → A)) (@K A A) = @idf A := rfl

/-! ## Link 12 (from 11): composition, as a branch -/

/-- B := S (K S) K. -/
def Bc {A M C : Type} : (M → C) → (A → M) → A → C :=
  @S (M → C) (A → M → C) ((A → M) → A → C)
    (@K ((A → M → C) → (A → M) → A → C) (M → C) (@S A M C))
    (@K (M → C) A)

theorem Bc_app {A M C : Type} (g : M → C) (f : A → M) (x : A) :
    Bc g f x = g (f x) := rfl

def comp {A M C : Type} (g : M → C) (f : A → M) : A → C := Bc g f

theorem comp_id_left {A B : Type} (f : A → B) : comp idf f = f := rfl
theorem comp_id_right {A B : Type} (f : A → B) : comp f idf = f := rfl

theorem comp_assoc {A B C D : Type} (h : C → D) (g : B → C) (f : A → B) :
    comp (comp h g) f = comp h (comp g f) := rfl

/-- The earlier links, rewritten with composition. -/
theorem tri1_comp {A : Type} : comp (@p1 A A) (@diag A) = @idf A := rfl
theorem e1_comp {A : Type} : @e1 A = comp (@diag A) (@p1 A A) := rfl
theorem e1_idem_comp {A : Type} : comp (@e1 A) (@e1 A) = @e1 A := rfl
theorem sw_sw_comp {A B : Type} : comp (@sw B A) (@sw A B) = @idf (Pair A B) := rfl

/-! ## Link 13 (from 7, 8): composition of relations -/

abbrev rcomp {A M C : Type} (R : A → M → Prop) (T : M → C → Prop)
    (a : A) (c : C) : Prop :=
  ∃ b, R a b ∧ T b c

theorem unit_left {A C : Type} (R : A → C → Prop) (a : A) (c : C) :
    rcomp E R a c ↔ R a c :=
  Iff.intro
    (fun h => match h with
      | ⟨_, hab, hr⟩ => transport (fun t => R t c) hab hr)
    (fun r => ⟨a, E_refl a, r⟩)

theorem unit_right {A C : Type} (R : A → C → Prop) (a : A) (c : C) :
    rcomp R E a c ↔ R a c :=
  Iff.intro
    (fun h => match h with
      | ⟨_, hr, hbc⟩ => transport' (fun t => R a t) hbc hr)
    (fun r => ⟨c, r, E_refl c⟩)

theorem rcomp_assoc {A B C D : Type}
    (R : A → B → Prop) (T : B → C → Prop) (U : C → D → Prop) (a : A) (d : D) :
    rcomp (rcomp R T) U a d ↔ rcomp R (rcomp T U) a d :=
  Iff.intro
    (fun h => match h with
      | ⟨c, ⟨b, r, t⟩, u⟩ => ⟨b, r, ⟨c, t, u⟩⟩)
    (fun h => match h with
      | ⟨b, r, ⟨c, t, u⟩⟩ => ⟨c, ⟨b, r, t⟩, u⟩)

/-! ## Link 14 (from 13): the kernel of a function -/

abbrev conv {A B : Type} (R : A → B → Prop) (b : B) (a : A) : Prop := R a b

abbrev rle {A B : Type} (R T : A → B → Prop) : Prop := ∀ a b, R a b → T a b

abbrev ker {A B : Type} (f : A → B → Prop) : A → A → Prop := rcomp f (conv f)

/-- k;k ≤ k, from "the value is one" (f°;f ≤ E). -/
theorem ker_sub {A B : Type} (f : A → B → Prop)
    (single : rle (rcomp (conv f) f) E) :
    rle (rcomp (ker f) (ker f)) (ker f) :=
  fun _ a'' h => match h with
    | ⟨a', ⟨b, hab, ha'b⟩, ⟨b', ha'b', ha''b'⟩⟩ =>
      ⟨b, hab,
        transport (fun t => f a'' t) (single b b' ⟨a', ha'b, ha'b'⟩) ha''b'⟩

/-- k ≤ k;k. -/
theorem ker_sup {A B : Type} (f : A → B → Prop) :
    rle (ker f) (rcomp (ker f) (ker f)) :=
  fun _ a' h => match h with
    | ⟨b, hab, ha'b⟩ => ⟨a', ⟨b, hab, ha'b⟩, ⟨b, ha'b, ha'b⟩⟩

/-- The kernel is symmetric. -/
theorem ker_symm {A B : Type} (f : A → B → Prop) (a a' : A) :
    ker f a a' → ker f a' a :=
  fun h => match h with
    | ⟨b, hab, ha'b⟩ => ⟨b, ha'b, hab⟩

/-- E ≤ k, from "a value exists". -/
theorem ker_refl {A B : Type} (f : A → B → Prop) (tot : ∀ a, ∃ b, f a b) :
    rle E (ker f) :=
  fun a _ h => match tot a with
    | ⟨b, hab⟩ => ⟨b, hab, transport' (fun t => f t b) h hab⟩

/-! ## Link 15 (from 12): the Yoneda step -/

/-- The value at the identity fixes the value at every arrow. -/
theorem yoneda
    (F : Type → Type)
    (map : ∀ (X Y : Type), (X → Y) → F X → F Y)
    (A : Type)
    (α : ∀ X : Type, (A → X) → F X)
    (nat : ∀ (X Y : Type) (g : X → Y) (h : A → X),
      α Y (comp g h) = map X Y g (α X h))
    (X : Type) (f : A → X) :
    α X f = map A X f (α A idf) :=
  nat A X f idf

/-- Back: every `x : F A` gives such a family, and its value at the identity is `x`. -/
theorem yoneda_back
    (F : Type → Type)
    (map : ∀ (X Y : Type), (X → Y) → F X → F Y)
    (map_id : ∀ (X : Type) (x : F X), map X X idf x = x)
    (map_comp : ∀ (X Y Z : Type) (g : Y → Z) (h : X → Y) (x : F X),
      map X Z (comp g h) x = map Y Z g (map X Y h x))
    (A : Type) (x : F A) :
    (∀ (X Y : Type) (g : X → Y) (h : A → X),
      map A Y (comp g h) x = map X Y g (map A X h x))
    ∧ map A A idf x = x :=
  ⟨fun X Y g h => map_comp A X Y g h x, map_id A x⟩

/-! ## Axiom check -/

#print axioms tri1
#print axioms pair_ext
#print axioms adj_tri2
#print axioms e1_idem
#print axioms E_symm
#print axioms E_trans
#print axioms E_app
#print axioms fn_tri2
#print axioms psi_phi
#print axioms phi_psi
#print axioms SKK
#print axioms Bc_app
#print axioms comp_assoc
#print axioms e1_idem_comp
#print axioms unit_left
#print axioms unit_right
#print axioms rcomp_assoc
#print axioms ker_sub
#print axioms ker_sup
#print axioms ker_refl
#print axioms yoneda
#print axioms yoneda_back

end IdChain
#print axioms IdChain.id_app
#print axioms IdChain.p1_mk
#print axioms IdChain.p2_mk
#print axioms IdChain.tri1_right
#print axioms IdChain.e_idem
#print axioms IdChain.e_fix
#print axioms IdChain.adj_tri1
#print axioms IdChain.E_refl
#print axioms IdChain.E_to_eq
#print axioms IdChain.E_of_eq
#print axioms IdChain.sw_sw
#print axioms IdChain.sw_diag
#print axioms IdChain.transport
#print axioms IdChain.transport'
#print axioms IdChain.sw_step
#print axioms IdChain.fn_tri1
#print axioms IdChain.K_app
#print axioms IdChain.S_app
#print axioms IdChain.SKK_app
#print axioms IdChain.comp_id_left
#print axioms IdChain.comp_id_right
#print axioms IdChain.tri1_comp
#print axioms IdChain.e1_comp
#print axioms IdChain.sw_sw_comp
#print axioms IdChain.ker_symm
