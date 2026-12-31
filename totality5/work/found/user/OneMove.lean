/-
  OneMove.lean
  One source, one move: idempotents and their fixed points.

  Seeds:  a = a,  and its negation.
  Move:   form an idempotent, look at what it fixes.

  Lean 4 core only. No imports. No axioms (see the end).

  Coverage, by link of the section:
    1-8    places, pairs, e1, sameness, transport
    9-12   terminal object, product, arrows (sandwich), currying, K, S
    13     solutions of equations, commuting idempotents, order
    14     K, S as the axioms of implication
    15     the Yoneda idempotent
    16-18  zero as the negation of a = a, double negation, or, some
    20     closure, least fixed point
    21-22  numbers, sum, product  (realised as "compose n times")
    23     integers: the normalising idempotent on pairs
    26     complex numbers and quaternions: i*i = -1, ij = k, ji = -k
           (computed on the core integers)
  Not in this file: 19 (topos, stated in the text), 24 (rationals),
  25 (reals), 27 (sheaves).
-/

namespace OneMove

/-! ## Links 1-8: places -/

def idf {A : Type} (x : A) : A := x

structure Pair (A B : Type) where
  fst : A
  snd : B

def diag {A : Type} (x : A) : Pair A A := Pair.mk x x
def p1 {A B : Type} (p : Pair A B) : A := p.fst
def p2 {A B : Type} (p : Pair A B) : B := p.snd

theorem tri1 {A : Type} (x : A) : p1 (diag x) = idf x := rfl

def e {A B : Type} (p : Pair A B) : Pair A B := Pair.mk (p1 p) (p2 p)

theorem e_idem {A B : Type} (p : Pair A B) : e (e p) = e p := rfl
theorem pair_ext {A B : Type} (p : Pair A B) : p = Pair.mk (p1 p) (p2 p) := rfl

def e1 {A : Type} (p : Pair A A) : Pair A A := diag (p1 p)

theorem e1_idem {A : Type} (p : Pair A A) : e1 (e1 p) = e1 p := rfl

/-- Sameness: the pair is fixed by `e1`. -/
abbrev E {A : Type} (x y : A) : Prop := e1 (Pair.mk x y) = Pair.mk x y

theorem E_refl {A : Type} (x : A) : E x x := Eq.refl (Pair.mk x x)
theorem E_to_eq {A : Type} {x y : A} (h : E x y) : x = y := congrArg p2 h
theorem E_of_eq {A : Type} {x y : A} (h : x = y) : E x y :=
  congrArg (fun t => Pair.mk x t) h

def sw {A B : Type} (p : Pair A B) : Pair B A := Pair.mk (p2 p) (p1 p)
theorem sw_sw {A B : Type} (p : Pair A B) : sw (sw p) = p := rfl

theorem transport {A : Type} {x y : A} (Q : A → Prop) (h : E x y) (q : Q y) : Q x :=
  Eq.mpr (congrArg (fun p => Q (p2 p)) h) q

theorem transport' {A : Type} {x y : A} (Q : A → Prop) (h : E x y) (q : Q x) : Q y :=
  Eq.mp (congrArg (fun p => Q (p2 p)) h) q

theorem E_symm {A : Type} {x y : A} (h : E x y) : E y x :=
  transport (fun t => E y t) h (E_refl y)

theorem E_trans {A : Type} {x y z : A} (h1 : E x y) (h2 : E y z) : E x z :=
  transport (fun t => E t z) h1 h2

theorem E_app {A B : Type} (f : A → B) {x y : A} (h : E x y) : E (f x) (f y) :=
  transport' (fun t => E (f x) (f t)) h (E_refl (f x))

/-! ## The move: idempotents -/

def Idem {A : Type} (a : A → A) : Prop := ∀ x, a (a x) = a x

theorem idem_id {A : Type} : Idem (@idf A) := fun _ => rfl
theorem idem_e {A B : Type} : Idem (@e A B) := fun _ => rfl
theorem idem_e1 {A : Type} : Idem (@e1 A) := fun _ => rfl

/-! ## Link 9: the terminal object -/

def konst {A : Type} (a : A) : A → A := fun _ => a

theorem konst_idem {A : Type} (a : A) : Idem (konst a) := fun _ => rfl

theorem konst_fix {A : Type} (a x : A) : konst a x = x ↔ x = a :=
  Iff.intro (fun h => Eq.symm h) (fun h => Eq.symm h)

/-- Every arrow into `konst a` is the constant one. -/
theorem to_konst {A B : Type} (a : A) (b : B → B) (f : B → A) :
    (fun x => konst a (f (b x))) = fun _ => a := rfl

/-! ## Link 10: products -/

def prod {A B : Type} (a : A → A) (b : B → B) (p : Pair A B) : Pair A B :=
  Pair.mk (a (p1 p)) (b (p2 p))

theorem prod_idem {A B : Type} {a : A → A} {b : B → B}
    (ha : Idem a) (hb : Idem b) : Idem (prod a b) :=
  fun p =>
    Eq.trans
      (congrArg (fun t => Pair.mk t (b (b (p2 p)))) (ha (p1 p)))
      (congrArg (fun t => Pair.mk (a (p1 p)) t) (hb (p2 p)))

theorem e_is_prod {A B : Type} : prod (@idf A) (@idf B) = @e A B := rfl

/-! ## Link 11: arrows are the fixed points of the sandwich -/

def sand {A B : Type} (a : A → A) (b : B → B) (f : A → B) : A → B :=
  fun x => b (f (a x))

theorem sand_idem {A B : Type} {a : A → A} {b : B → B}
    (ha : Idem a) (hb : Idem b) (f : A → B) (x : A) :
    sand a b (sand a b f) x = sand a b f x :=
  Eq.trans (hb (f (a (a x)))) (congrArg (fun t => b (f t)) (ha x))

def Arr {A B : Type} (a : A → A) (b : B → B) (f : A → B) : Prop :=
  ∀ x, sand a b f x = f x

/-- The idempotent is its own identity arrow. -/
theorem arr_id {A : Type} {a : A → A} (ha : Idem a) : Arr a a a :=
  fun x => Eq.trans (ha (a x)) (ha x)

/-- Right unit law: f ∘ a = f. -/
theorem arr_right {A B : Type} {a : A → A} {b : B → B} {f : A → B}
    (ha : Idem a) (hf : Arr a b f) (x : A) : f (a x) = f x :=
  Eq.trans (Eq.symm (hf (a x)))
    (Eq.trans (congrArg (fun t => b (f t)) (ha x)) (hf x))

/-- Left unit law: b ∘ f = f. -/
theorem arr_left {A B : Type} {a : A → A} {b : B → B} {f : A → B}
    (hb : Idem b) (hf : Arr a b f) (x : A) : b (f x) = f x :=
  Eq.trans (congrArg b (Eq.symm (hf x)))
    (Eq.trans (hb (f (a x))) (hf x))

/-- Composition: arrows compose to an arrow. -/
theorem arr_comp {A B C : Type} {a : A → A} {b : B → B} {c : C → C}
    {f : A → B} {g : B → C}
    (ha : Idem a) (hc : Idem c) (hf : Arr a b f) (hg : Arr b c g) :
    Arr a c (fun x => g (f x)) :=
  fun x =>
    Eq.trans (congrArg (fun t => c (g t)) (arr_right ha hf x))
      (arr_left hc hg (f x))

/-- Associativity: doing maps in a row has no brackets. -/
theorem comp_assoc {A B C D : Type} (h : C → D) (g : B → C) (f : A → B) :
    (fun x => h ((fun y => g (f y)) x)) = (fun x => (fun y => h (g y)) (f x)) := rfl

/-- Links 4 and 7 read as arrows: Δ : id → e1 and π₁ : e1 → id. -/
theorem diag_arr {A : Type} : Arr (@idf A) (@e1 A) (@diag A) := fun _ => rfl
theorem p1_arr {A : Type} : Arr (@e1 A) (@idf A) (@p1 A A) := fun _ => rfl
theorem p1_diag {A : Type} (x : A) : p1 (diag x) = x := rfl
theorem diag_p1 {A : Type} (p : Pair A A) : diag (p1 p) = e1 p := rfl

/-! ## Link 12: currying -/

def phi {A B C : Type} (k : Pair A B → C) (x : A) (y : B) : C := k (Pair.mk x y)
def psi {A B C : Type} (h : A → B → C) (p : Pair A B) : C := h (p1 p) (p2 p)

theorem psi_phi {A B C : Type} (k : Pair A B → C) : psi (phi k) = k := rfl
theorem phi_psi {A B C : Type} (h : A → B → C) : phi (psi h) = h := rfl

theorem curry_arr {A B C : Type} {a : A → A} {b : B → B} {c : C → C}
    {k : Pair A B → C} (hk : Arr (prod a b) c k) (x : A) (y : B) :
    c (phi k (a x) (b y)) = phi k x y :=
  hk (Pair.mk x y)

theorem uncurry_arr {A B C : Type} {a : A → A} {b : B → B} {c : C → C}
    {h : A → B → C} (hh : ∀ x y, c (h (a x) (b y)) = h x y) :
    Arr (prod a b) c (psi h) :=
  fun p => hh (p1 p) (p2 p)

def eta {A B : Type} (a : A → A) (b : B → B) : A → B → Pair A B := phi (prod a b)

theorem eta_app {A B : Type} (a : A → A) (b : B → B) (x : A) (y : B) :
    eta a b x y = Pair.mk (a x) (b y) := rfl

def eps {B C : Type} (b : B → B) (c : C → C) (p : Pair (B → C) B) : C :=
  c ((p1 p) (b (p2 p)))

/-- Triangle 1. -/
theorem tri_one {A B : Type} {a : A → A} {b : B → B}
    (ha : Idem a) (hb : Idem b) (x : A) (y : B) :
    eps b (prod a b) (Pair.mk (eta a b x) y) = Pair.mk (a x) (b y) :=
  Eq.trans
    (congrArg (fun t => Pair.mk t (b (b (b y)))) (ha x))
    (congrArg (fun t => Pair.mk (a x) t) (Eq.trans (hb (b y)) (hb y)))

/-- Triangle 2: the map y ↦ ε(f, y) is the sandwich of f. -/
theorem tri_two {B C : Type} (b : B → B) (c : C → C) (f : B → C) :
    (fun y => eps b c (Pair.mk f y)) = sand b c f := rfl

/-- Triangle 2 on an arrow: extensionality. -/
theorem tri_two_arr {B C : Type} {b : B → B} {c : C → C} {f : B → C}
    (hf : Arr b c f) (y : B) : eps b c (Pair.mk f y) = f y := hf y

/-- The combinators, at the identity idempotents. -/
def K {A B : Type} (x : A) (_y : B) : A := x
def S {A B C : Type} (f : A → B → C) (g : A → B) (x : A) : C := f x (g x)

theorem SKK {A : Type} : @S A (A → A) A (@K A (A → A)) (@K A A) = @idf A := rfl

def Bc {A M C : Type} : (M → C) → (A → M) → A → C :=
  @S (M → C) (A → M → C) ((A → M) → A → C)
    (@K ((A → M → C) → (A → M) → A → C) (M → C) (@S A M C))
    (@K (M → C) A)

theorem Bc_app {A M C : Type} (g : M → C) (f : A → M) (x : A) :
    Bc g f x = g (f x) := rfl

/-! ## Link 13: solutions of equations; commuting idempotents; order -/

def Sol {X A : Type} (f g : X → A) (x : X) : Prop := E (f x) (g x)

theorem sol_iff {X A : Type} (f g : X → A) (x : X) : Sol f g x ↔ f x = g x :=
  Iff.intro (fun h => E_to_eq h) (fun h => E_of_eq h)

theorem sol_refl {X A : Type} (f : X → A) (x : X) : Sol f f x := E_refl (f x)

theorem comp_idem {X : Type} {u v : X → X}
    (hu : Idem u) (hv : Idem v) (hc : ∀ y, u (v y) = v (u y)) :
    Idem (fun x => u (v x)) :=
  fun x =>
    Eq.trans
      (congrArg u (Eq.trans (Eq.symm (hc (v x))) (congrArg u (hv x))))
      (hu (v x))

theorem fix_both {X : Type} {u v : X → X} {x : X}
    (h : u x = x) (h' : v x = x) : u (v x) = x :=
  Eq.trans (congrArg u h') h

theorem fix_left {X : Type} {u v : X → X} {x : X}
    (hu : Idem u) (h : u (v x) = x) : u x = x :=
  Eq.trans (congrArg u (Eq.symm h)) (Eq.trans (hu (v x)) h)

theorem fix_right {X : Type} {u v : X → X} {x : X}
    (hv : Idem v) (hc : ∀ y, u (v y) = v (u y)) (h : u (v x) = x) : v x = x :=
  Eq.trans (congrArg v (Eq.symm h))
    (Eq.trans (Eq.trans (Eq.symm (hc (v x))) (congrArg u (hv x))) h)

/-- The order on idempotents. -/
def ile {X : Type} (u v : X → X) : Prop := ∀ x, v (u x) = u x

theorem ile_refl {X : Type} {u : X → X} (hu : Idem u) : ile u u := fun x => hu x

/-! ## Link 14: K and S as the axioms of implication -/

theorem ax_K {P Q : Prop} : P → Q → P := fun p _ => p
theorem ax_S {P Q R : Prop} : (P → Q → R) → (P → Q) → P → R := fun f g p => f p (g p)
theorem detach {P Q : Prop} : (P → Q) → P → Q := fun f p => f p
theorem id_from_SK {P : Prop} : P → P := @ax_S P (P → P) P ax_K ax_K

/-! ## Link 15: the Yoneda idempotent -/

def yN (F : Type → Type) (map : ∀ (X Y : Type), (X → Y) → F X → F Y)
    (A : Type) (α : ∀ X : Type, (A → X) → F X) : ∀ X : Type, (A → X) → F X :=
  fun X f => map A X f (α A idf)

theorem yN_idem (F : Type → Type) (map : ∀ (X Y : Type), (X → Y) → F X → F Y)
    (map_id : ∀ (X : Type) (x : F X), map X X idf x = x)
    (A : Type) (α : ∀ X : Type, (A → X) → F X) (X : Type) (f : A → X) :
    yN F map A (yN F map A α) X f = yN F map A α X f :=
  congrArg (map A X f) (map_id A (α A idf))

/-- A natural family is a fixed point of `yN`. -/
theorem yN_fix (F : Type → Type) (map : ∀ (X Y : Type), (X → Y) → F X → F Y)
    (A : Type) (α : ∀ X : Type, (A → X) → F X)
    (nat : ∀ (X Y : Type) (g : X → Y) (h : A → X),
      α Y (fun x => g (h x)) = map X Y g (α X h))
    (X : Type) (f : A → X) :
    α X f = yN F map A α X f :=
  nat A X f idf

/-! ## Links 16-18: the negative side -/

/-- One: a = a. -/
def OneP : Prop := ∀ (A : Type) (a : A), a = a

theorem one_holds : OneP := fun _ _ => rfl

/-- Zero: the negation of a = a. From it anything follows. -/
def ZeroP : Prop := ∀ C : Prop, OneP → C

theorem zero_elim (h : ZeroP) (C : Prop) : C := h C one_holds

/-- The two seeds differ. -/
theorem one_ne_zero : OneP = ZeroP → ZeroP := fun h => Eq.mp h one_holds

abbrev Not' (P : Prop) : Prop := P → ZeroP

theorem dn_in {P : Prop} : P → Not' (Not' P) := fun p k => k p

theorem dn_triple {P : Prop} : Not' (Not' (Not' P)) → Not' P :=
  fun n p => n (fun k => k p)

/-- Double negation is idempotent. -/
theorem dn_idem {P : Prop} : Not' (Not' (Not' (Not' P))) ↔ Not' (Not' P) :=
  Iff.intro (fun h => dn_triple h) (fun h => dn_in h)

structure Both (P Q : Prop) : Prop where
  l : P
  r : Q

abbrev Or' (P Q : Prop) : Prop := Not' (Both (Not' P) (Not' Q))

theorem inl' {P Q : Prop} (p : P) : Or' P Q := fun w => w.l p
theorem inr' {P Q : Prop} (q : Q) : Or' P Q := fun w => w.r q

/-- P or not P. -/
theorem lem' (P : Prop) : Or' P (Not' P) := fun w => w.r w.l

theorem demorgan {P Q : Prop} : Not' (Or' P Q) ↔ Both (Not' P) (Not' Q) :=
  Iff.intro
    (fun n => Both.mk (fun p => n (inl' p)) (fun q => n (inr' q)))
    (fun w o => o w)

abbrev Some' {A : Type} (R : A → Prop) : Prop := Not' (∀ b, Not' (R b))

theorem some_intro {A : Type} {R : A → Prop} (b : A) (r : R b) : Some' R :=
  fun w => w b r

/-! ## Link 20: closure and the least fixed point -/

def cl {X : Type} (Φ : (X → Prop) → X → Prop) (P : X → Prop) (x : X) : Prop :=
  ∀ Q : X → Prop, (∀ y, P y → Q y) → (∀ y, Φ Q y → Q y) → Q x

def Mono {X : Type} (Φ : (X → Prop) → X → Prop) : Prop :=
  ∀ P Q : X → Prop, (∀ y, P y → Q y) → ∀ y, Φ P y → Φ Q y

theorem le_cl {X : Type} {Φ : (X → Prop) → X → Prop} (P : X → Prop) (y : X)
    (h : P y) : cl Φ P y :=
  fun _ hPQ _ => hPQ y h

theorem cl_closed {X : Type} {Φ : (X → Prop) → X → Prop} (m : Mono Φ)
    (P : X → Prop) (y : X) (h : Φ (cl Φ P) y) : cl Φ P y :=
  fun Q hPQ hQ => hQ y (m (cl Φ P) Q (fun _ hz => hz Q hPQ hQ) y h)

/-- Closure is idempotent. -/
theorem cl_idem {X : Type} {Φ : (X → Prop) → X → Prop} (m : Mono Φ)
    (P : X → Prop) (x : X) : cl Φ (cl Φ P) x ↔ cl Φ P x :=
  Iff.intro
    (fun h => h (cl Φ P) (fun _ hy => hy) (fun y hy => cl_closed m P y hy))
    (fun h => le_cl (cl Φ P) x h)

/-- The least fixed point: the closure of zero. -/
def mu {X : Type} (Φ : (X → Prop) → X → Prop) : X → Prop := cl Φ (fun _ => ZeroP)

theorem mu_closed {X : Type} {Φ : (X → Prop) → X → Prop} (m : Mono Φ) (y : X)
    (h : Φ (mu Φ) y) : mu Φ y :=
  cl_closed m (fun _ => ZeroP) y h

theorem mu_open {X : Type} {Φ : (X → Prop) → X → Prop} (m : Mono Φ) (x : X)
    (h : mu Φ x) : Φ (mu Φ) x :=
  h (Φ (mu Φ))
    (fun y z => zero_elim z (Φ (mu Φ) y))
    (fun y hy => m (Φ (mu Φ)) (mu Φ) (fun z hz => mu_closed m z hz) y hy)

/-! ## Links 21-22: numbers, realised as "compose n times" -/

abbrev Num : Type 1 := ∀ A : Type, (A → A) → A → A

def zero : Num := fun _ _ a => a
def succ (n : Num) : Num := fun A f a => f (n A f a)

def add (m n : Num) : Num := fun A f a => n A f (m A f a)
def mul (m n : Num) : Num := fun A f a => n A (m A f) a

theorem add_zero (m : Num) : add m zero = m := rfl
theorem add_succ (m n : Num) : add m (succ n) = succ (add m n) := rfl
theorem mul_zero (m : Num) : mul m zero = zero := rfl
theorem mul_succ (m n : Num) : mul m (succ n) = add (mul m n) m := rfl

/-- One is the identity. -/
theorem one_is_id (A : Type) (f : A → A) : succ zero A f = f := rfl

/-- Being a number: the closure of zero under successor. -/
def IsNat (n : Num) : Prop :=
  ∀ P : Num → Prop, P zero → (∀ m, P m → P (succ m)) → P n

theorem isNat_zero : IsNat zero := fun _ h0 _ => h0

theorem isNat_succ {n : Num} (h : IsNat n) : IsNat (succ n) :=
  fun P h0 hs => hs n (h P h0 hs)

theorem num_ind (P : Num → Prop) (h0 : P zero) (hs : ∀ m, P m → P (succ m))
    {n : Num} (h : IsNat n) : P n := h P h0 hs

def Same (m n : Num) : Prop :=
  ∀ (A : Type) (f : A → A) (a : A), m A f a = n A f a

theorem same_refl (n : Num) : Same n n := fun _ _ _ => rfl

/-- 0 is not a successor: read at (Ω, K 0, 1). -/
theorem zero_ne_succ (n : Num) : Same zero (succ n) → ZeroP :=
  fun h => one_ne_zero (h Prop (fun _ => ZeroP) OneP)

def shift {A : Type} (f : A → A) (p : Pair A A) : Pair A A :=
  Pair.mk (f (p1 p)) (p1 p)

theorem left_read (A : Type) (f : A → A) (a : A) {n : Num} (h : IsNat n) :
    p1 (n (Pair A A) (shift f) (diag a)) = n A f a :=
  h (fun k => p1 (k (Pair A A) (shift f) (diag a)) = k A f a)
    rfl
    (fun _ ih => congrArg f ih)

theorem right_read (A : Type) (f : A → A) (a : A) (n : Num) :
    p2 (succ n (Pair A A) (shift f) (diag a))
      = p1 (n (Pair A A) (shift f) (diag a)) := rfl

/-- Successor is injective. -/
theorem succ_inj {m n : Num} (hm : IsNat m) (hn : IsNat n)
    (h : Same (succ m) (succ n)) : Same m n :=
  fun A f a =>
    Eq.trans (Eq.symm (left_read A f a hm))
      (Eq.trans
        (congrArg p2 (h (Pair A A) (shift f) (diag a)))
        (left_read A f a hn))

/-! ## Link 23: the integers as fixed points of a normalising idempotent -/

inductive Nt : Type where
  | z : Nt
  | s : Nt → Nt

def pred : Nt → Nt
  | Nt.z => Nt.z
  | Nt.s a => a

/-- Truncated subtraction. -/
def monus (a : Nt) : Nt → Nt
  | Nt.z => a
  | Nt.s b => pred (monus a b)

theorem zm : ∀ b : Nt, monus Nt.z b = Nt.z
  | Nt.z => rfl
  | Nt.s b => congrArg pred (zm b)

theorem monus_ss (a : Nt) : ∀ b : Nt, monus (Nt.s a) (Nt.s b) = monus a b
  | Nt.z => rfl
  | Nt.s b => congrArg pred (monus_ss a b)

theorem mm : ∀ a : Nt, monus a a = Nt.z
  | Nt.z => rfl
  | Nt.s a => Eq.trans (monus_ss a a) (mm a)

theorem monus_swap : ∀ a b : Nt, monus (monus a b) (monus b a) = monus a b
  | Nt.z, b => congrArg (fun t => monus t b) (zm b)
  | Nt.s a, Nt.z => congrArg (fun t => monus (Nt.s a) t) (zm (Nt.s a))
  | Nt.s a, Nt.s b =>
    Eq.trans
      (congrArg (fun t => monus t (monus (Nt.s b) (Nt.s a))) (monus_ss a b))
      (Eq.trans
        (congrArg (fun t => monus (monus a b) t) (monus_ss b a))
        (Eq.trans (monus_swap a b) (Eq.symm (monus_ss a b))))

def norm (p : Pair Nt Nt) : Pair Nt Nt :=
  Pair.mk (monus (p1 p) (p2 p)) (monus (p2 p) (p1 p))

/-- The normalisation is idempotent; its fixed points are the integers. -/
theorem norm_idem : Idem norm :=
  fun p =>
    Eq.trans
      (congrArg
        (fun t => Pair.mk t (monus (monus (p2 p) (p1 p)) (monus (p1 p) (p2 p))))
        (monus_swap (p1 p) (p2 p)))
      (congrArg (fun t => Pair.mk (monus (p1 p) (p2 p)) t)
        (monus_swap (p2 p) (p1 p)))

/-- The diagonal is zero. -/
theorem norm_diag (a : Nt) : norm (diag a) = Pair.mk Nt.z Nt.z :=
  Eq.trans
    (congrArg (fun t => Pair.mk t (monus a a)) (mm a))
    (congrArg (fun t => Pair.mk Nt.z t) (mm a))

/-- Negation is the swap. -/
theorem norm_sw (p : Pair Nt Nt) : norm (sw p) = sw (norm p) := rfl

/-! ## Link 26: pairs with conjugation, computed on the core integers -/

abbrev Cx : Type := Pair Int Int

def cmul (x y : Cx) : Cx :=
  Pair.mk (p1 x * p1 y - p2 y * p2 x) (p2 y * p1 x + p2 x * p1 y)
def cconj (x : Cx) : Cx := Pair.mk (p1 x) (- p2 x)
def cneg (x : Cx) : Cx := Pair.mk (- p1 x) (- p2 x)
def cadd (x y : Cx) : Cx := Pair.mk (p1 x + p1 y) (p2 x + p2 y)
def csub (x y : Cx) : Cx := Pair.mk (p1 x - p1 y) (p2 x - p2 y)

def c0 : Cx := Pair.mk 0 0
def c1 : Cx := Pair.mk 1 0
def ci : Cx := Pair.mk 0 1

/-- i * i = -1. -/
theorem ci_sq : cmul ci ci = (Pair.mk (-1) 0 : Cx) := rfl

abbrev Hq : Type := Pair Cx Cx

def hmul (x y : Hq) : Hq :=
  Pair.mk
    (csub (cmul (p1 x) (p1 y)) (cmul (cconj (p2 y)) (p2 x)))
    (cadd (cmul (p2 y) (p1 x)) (cmul (p2 x) (cconj (p1 y))))
def hneg (x : Hq) : Hq := Pair.mk (cneg (p1 x)) (cneg (p2 x))

def hi : Hq := Pair.mk ci c0
def hj : Hq := Pair.mk c0 c1
def hk : Hq := Pair.mk c0 ci

/-- ij = k and ji = -k: commutativity is lost. -/
theorem ij_eq_k : hmul hi hj = hk := rfl
theorem ji_eq_neg_k : hmul hj hi = hneg hk := rfl

/-! ## Axiom check -/

#print axioms E_trans
#print axioms konst_fix
#print axioms prod_idem
#print axioms sand_idem
#print axioms arr_id
#print axioms arr_comp
#print axioms curry_arr
#print axioms uncurry_arr
#print axioms tri_one
#print axioms tri_two_arr
#print axioms SKK
#print axioms Bc_app
#print axioms comp_idem
#print axioms fix_right
#print axioms yN_idem
#print axioms yN_fix
#print axioms one_ne_zero
#print axioms dn_idem
#print axioms lem'
#print axioms demorgan
#print axioms cl_idem
#print axioms mu_open
#print axioms mul_succ
#print axioms zero_ne_succ
#print axioms succ_inj
#print axioms norm_idem
#print axioms norm_diag
#print axioms ci_sq
#print axioms ij_eq_k
#print axioms ji_eq_neg_k

end OneMove
#print axioms OneMove.tri1
#print axioms OneMove.e_idem
#print axioms OneMove.pair_ext
#print axioms OneMove.e1_idem
#print axioms OneMove.E_refl
#print axioms OneMove.E_to_eq
#print axioms OneMove.E_of_eq
#print axioms OneMove.sw_sw
#print axioms OneMove.transport
#print axioms OneMove.transport'
#print axioms OneMove.E_symm
#print axioms OneMove.E_app
#print axioms OneMove.idem_id
#print axioms OneMove.idem_e
#print axioms OneMove.idem_e1
#print axioms OneMove.konst_idem
#print axioms OneMove.to_konst
#print axioms OneMove.e_is_prod
#print axioms OneMove.arr_right
#print axioms OneMove.arr_left
#print axioms OneMove.comp_assoc
#print axioms OneMove.diag_arr
#print axioms OneMove.p1_arr
#print axioms OneMove.p1_diag
#print axioms OneMove.diag_p1
#print axioms OneMove.psi_phi
#print axioms OneMove.phi_psi
#print axioms OneMove.eta_app
#print axioms OneMove.tri_two
#print axioms OneMove.sol_iff
#print axioms OneMove.sol_refl
#print axioms OneMove.fix_both
#print axioms OneMove.fix_left
#print axioms OneMove.ile_refl
#print axioms OneMove.ax_K
#print axioms OneMove.ax_S
#print axioms OneMove.detach
#print axioms OneMove.id_from_SK
#print axioms OneMove.one_holds
#print axioms OneMove.zero_elim
#print axioms OneMove.dn_in
#print axioms OneMove.dn_triple
#print axioms OneMove.inl'
#print axioms OneMove.inr'
#print axioms OneMove.some_intro
#print axioms OneMove.le_cl
#print axioms OneMove.cl_closed
#print axioms OneMove.mu_closed
#print axioms OneMove.add_zero
#print axioms OneMove.add_succ
#print axioms OneMove.mul_zero
#print axioms OneMove.one_is_id
#print axioms OneMove.isNat_zero
#print axioms OneMove.isNat_succ
#print axioms OneMove.num_ind
#print axioms OneMove.same_refl
#print axioms OneMove.left_read
#print axioms OneMove.right_read
#print axioms OneMove.zm
#print axioms OneMove.monus_ss
#print axioms OneMove.mm
#print axioms OneMove.monus_swap
#print axioms OneMove.norm_sw
