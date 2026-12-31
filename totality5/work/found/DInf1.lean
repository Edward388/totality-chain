/-
  T116, Scott's D∞, part 1. found/DInf1 — ω-chain complete pointed
  preorders with sups of chains (the sup takes the chain proof, so the
  function space is constructive), continuous maps, the function space
  CPO [A → B] (pointwise order and sups), and the tower D_0 = Sierpinski
  (Prop), D_{n+1} = [D_n → D_n] with embedding–projection pairs
  e_0 x = const x, p_0 f = f ⊥, e_{n+1} f = e_n ∘ f ∘ p_n,
  p_{n+1} g = p_n ∘ g ∘ e_n:  p_n ∘ e_n ≈ id and e_n ∘ p_n ≤ id.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace DI

universe u

structure CPO where
  D : Type u
  le : D → D → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  bot : D
  bot_le : ∀ a, le bot a
  sup : (c : Nat → D) → (∀ n, le (c n) (c (n + 1))) → D
  sup_ub : ∀ (c : Nat → D) (hc : ∀ n, le (c n) (c (n + 1))) n, le (c n) (sup c hc)
  sup_least : ∀ (c : Nat → D) (hc : ∀ n, le (c n) (c (n + 1))) x, (∀ n, le (c n) x) → le (sup c hc) x

def Chain (A : CPO.{u}) (c : Nat → A.D) : Prop := ∀ n, A.le (c n) (c (n + 1))

def Eqv (A : CPO.{u}) (a b : A.D) : Prop := A.le a b ∧ A.le b a

theorem eqv_refl (A : CPO.{u}) (a : A.D) : Eqv A a a := ⟨A.le_refl a, A.le_refl a⟩
theorem eqv_symm (A : CPO.{u}) {a b : A.D} (h : Eqv A a b) : Eqv A b a := ⟨h.2, h.1⟩
theorem eqv_trans (A : CPO.{u}) {a b c : A.D} (h : Eqv A a b) (k : Eqv A b c) : Eqv A a c :=
  ⟨A.le_trans h.1 k.1, A.le_trans k.2 h.2⟩

theorem sup_mono (A : CPO.{u}) (c d : Nat → A.D) (hc : Chain A c) (hd : Chain A d) (h : ∀ n, A.le (c n) (d n)) :
    A.le (A.sup c hc) (A.sup d hd) :=
  A.sup_least c hc _ (fun n => A.le_trans (h n) (A.sup_ub d hd n))

/-- continuous maps -/
structure CMap (A B : CPO.{u}) where
  f : A.D → B.D
  mono : ∀ {a b}, A.le a b → B.le (f a) (f b)
  cont : ∀ (c : Nat → A.D) (hc : Chain A c), B.le (f (A.sup c hc)) (B.sup (fun n => f (c n)) (fun n => mono (hc n)))

theorem cmap_sup {A B : CPO.{u}} (g : CMap A B) (c : Nat → A.D) (hc : Chain A c) :
    Eqv B (g.f (A.sup c hc)) (B.sup (fun n => g.f (c n)) (fun n => g.mono (hc n))) :=
  ⟨g.cont c hc, B.sup_least _ _ _ (fun n => g.mono (A.sup_ub c hc n))⟩

def cid (A : CPO.{u}) : CMap A A := ⟨fun x => x, fun h => h, fun _ _ => A.le_refl _⟩

def ccomp {A B C : CPO.{u}} (g : CMap B C) (h : CMap A B) : CMap A C :=
  ⟨fun x => g.f (h.f x), fun e => g.mono (h.mono e), fun c hc =>
    C.le_trans (g.mono (h.cont c hc)) (g.cont _ (fun n => h.mono (hc n)))⟩

def cconst (A : CPO.{u}) {B : CPO.{u}} (b : B.D) : CMap A B :=
  ⟨fun _ => b, fun _ => B.le_refl _, fun _ _ => B.sup_ub (fun _ => b) (fun _ => B.le_refl _) 0⟩

/-- the function space CPO [A → B] -/
def fn (A B : CPO.{u}) : CPO.{u} where
  D := CMap A B
  le g h := ∀ x, B.le (g.f x) (h.f x)
  le_refl _ _ := B.le_refl _
  le_trans h1 h2 x := B.le_trans (h1 x) (h2 x)
  bot := cconst A B.bot
  bot_le _ _ := B.bot_le _
  sup c hc := ⟨fun x => B.sup (fun n => (c n).f x) (fun n => hc n x),
    fun e => sup_mono B _ _ _ _ (fun n => (c n).mono e),
    fun d hd => B.sup_least _ _ _ (fun n =>
      B.le_trans ((c n).cont d hd) (B.sup_least _ _ _ (fun m =>
        B.le_trans (B.sup_ub (fun k => (c k).f (d m)) (fun k => hc k (d m)) n)
          (B.sup_ub (fun m => B.sup (fun k => (c k).f (d m)) (fun k => hc k (d m)))
            (fun m => sup_mono B _ _ _ _ (fun k => (c k).mono (hd m))) m))))⟩
  sup_ub c hc n x := B.sup_ub (fun n => (c n).f x) (fun n => hc n x) n
  sup_least _ _ _ h x := B.sup_least _ _ _ (fun n => h n x)

/-! ## the tower -/

/-- the Sierpinski space: propositions ordered by implication -/
def sier : CPO.{0} where
  D := Prop
  le a b := a → b
  le_refl _ h := h
  le_trans h1 h2 x := h2 (h1 x)
  bot := False
  bot_le _ h := h.elim
  sup c _ := ∃ n, c n
  sup_ub _ _ n h := ⟨n, h⟩
  sup_least _ _ _ h := fun ⟨n, hn⟩ => h n hn

def D : Nat → CPO.{0}
  | 0 => sier
  | n + 1 => fn (D n) (D n)

/-- conjugation g ∘ f ∘ h, continuous in f -/
def conj {A B C E : CPO.{0}} (g : CMap B C) (h : CMap E A) : CMap (fn A B) (fn E C) :=
  ⟨fun f => ccomp g (ccomp f h), fun e x => g.mono (e (h.f x)), fun _ hc x => g.cont _ (fun n => hc n (h.f x))⟩

/-- the embedding–projection pairs -/
def ep : (n : Nat) → CMap (D n) (D (n + 1)) × CMap (D (n + 1)) (D n)
  | 0 => (⟨fun x => cconst sier x, fun e _ => e, fun _ _ _ => fun h => h⟩,
          ⟨fun f => f.f False, fun e => e False, fun _ _ => fun h => h⟩)
  | n + 1 => (conj (ep n).1 (ep n).2, conj (ep n).2 (ep n).1)

def e (n : Nat) : CMap (D n) (D (n + 1)) := (ep n).1
def p (n : Nat) : CMap (D (n + 1)) (D n) := (ep n).2

/-- p ∘ e ≈ id and e ∘ p ≤ id -/
theorem pe : (n : Nat) → ∀ x, Eqv (D n) ((p n).f ((e n).f x)) x
  | 0, _ => ⟨fun h => h, fun h => h⟩
  | n + 1, f => ⟨fun x => (D n).le_trans ((pe n _).1) (f.mono ((pe n x).1)),
                 fun x => (D n).le_trans (f.mono ((pe n x).2)) ((pe n _).2)⟩

theorem ep_le : (n : Nat) → ∀ y, (D (n + 1)).le ((e n).f ((p n).f y)) y
  | 0, f => fun _ => f.mono (fun h => h.elim)
  | n + 1, g => fun x => (D (n + 1)).le_trans (ep_le n _) (g.mono (ep_le n x))

end DI

end Found

#print axioms Found.DI.fn
#print axioms Found.DI.pe
#print axioms Found.DI.ep_le
#print axioms Found.DI.eqv_refl
#print axioms Found.DI.eqv_symm
#print axioms Found.DI.eqv_trans
#print axioms Found.DI.sup_mono
#print axioms Found.DI.cmap_sup
