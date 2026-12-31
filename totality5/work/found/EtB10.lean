/-
  T209 (Lawvere–Mitchell), direction B, part 10. found/EtB10 — Δ₀-separation
  for candidate sets of an ETCS model. Bounded formulas (KP.D0) are read on
  environments of nodes (bounded quantifiers range over members); the
  reading respects equivalence. Each variable of a formula lives in a known
  graph (a bound variable in the graph of its bound), so the formula
  translates into the internal language, with membership and equality read
  through the largest bisimulations; the translation is correct, and
  collecting the members that satisfy it gives the separated set.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB9
import found.KP

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

def consN (d : Nd E) (ρ : Nat → Nd E) : Nat → Nd E
  | 0 => d
  | n + 1 => ρ n

/-- bounded formulas read on nodes -/
def satN : KP.D0 → (Nat → Nd E) → Prop
  | .mem i j, ρ => MemN E (ρ i) (ρ j)
  | .eq i j, ρ => Eqv E (ρ i) (ρ j)
  | .bot, _ => False
  | .and a b, ρ => satN a ρ ∧ satN b ρ
  | .or a b, ρ => satN a ρ ∨ satN b ρ
  | .imp a b, ρ => satN a ρ → satN b ρ
  | .ball n a, ρ => ∀ d, MemN E d (ρ n) → satN a (consN E d ρ)
  | .bex n a, ρ => ∃ d, MemN E d (ρ n) ∧ satN a (consN E d ρ)

theorem eqv_r (K : CP.Classical') {a b c : Nd E} (h1 : Eqv E a b) (h2 : Eqv E c b) : Eqv E a c :=
  eqv_trans E K h1 (eqv_symm E K h2)

/-- the reading respects equivalence of environments -/
theorem satN_resp (K : CP.Classical') : (φ : KP.D0) → {ρ σ : Nat → Nd E} → (∀ n, Eqv E (ρ n) (σ n)) →
    (satN E φ ρ ↔ satN E φ σ)
  | .mem i j, _, _, h => ⟨fun m => memN_r E K (h j) (memN_l E K (h i) m),
      fun m => memN_r E K (eqv_symm E K (h j)) (memN_l E K (eqv_symm E K (h i)) m)⟩
  | .eq i j, _, _, h => ⟨fun e => eqv_trans E K (eqv_symm E K (h i)) (eqv_trans E K e (h j)),
      fun e => eqv_trans E K (h i) (eqv_trans E K e (eqv_symm E K (h j)))⟩
  | .bot, _, _, _ => Iff.rfl
  | .and a b, _, _, h => ⟨fun ⟨x, y⟩ => ⟨(satN_resp K a h).1 x, (satN_resp K b h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(satN_resp K a h).2 x, (satN_resp K b h).2 y⟩⟩
  | .or a b, _, _, h => ⟨fun o => o.elim (fun x => .inl ((satN_resp K a h).1 x)) (fun y => .inr ((satN_resp K b h).1 y)),
      fun o => o.elim (fun x => .inl ((satN_resp K a h).2 x)) (fun y => .inr ((satN_resp K b h).2 y))⟩
  | .imp a b, _, _, h => ⟨fun f x => (satN_resp K b h).1 (f ((satN_resp K a h).2 x)),
      fun f x => (satN_resp K b h).2 (f ((satN_resp K a h).1 x))⟩
  | .ball n a, ρ, σ, h =>
    have hc : ∀ d, ∀ k, Eqv E (consN E d ρ k) (consN E d σ k) := fun _ k => match k with
      | 0 => eqv_refl E K _ _
      | k + 1 => h k
    ⟨fun f d m => (satN_resp K a (hc d)).1 (f d (memN_r E K (eqv_symm E K (h n)) m)),
     fun f d m => (satN_resp K a (hc d)).2 (f d (memN_r E K (h n) m))⟩
  | .bex n a, ρ, σ, h =>
    have hc : ∀ d, ∀ k, Eqv E (consN E d ρ k) (consN E d σ k) := fun _ k => match k with
      | 0 => eqv_refl E K _ _
      | k + 1 => h k
    ⟨fun ⟨d, m, s⟩ => ⟨d, memN_r E K (h n) m, (satN_resp K a (hc d)).1 s⟩,
     fun ⟨d, m, s⟩ => ⟨d, memN_r E K (eqv_symm E K (h n)) m, (satN_resp K a (hc d)).2 s⟩⟩

theorem satN_cons (K : CP.Classical') (φ : KP.D0) {d d' : Nd E} (e : Eqv E d d') (ρ : Nat → Nd E)
    (h : satN E φ (consN E d ρ)) : satN E φ (consN E d' ρ) :=
  (satN_resp E K φ (ρ := consN E d ρ) (σ := consN E d' ρ) (fun k => match k with
    | 0 => e
    | _ + 1 => eqv_refl E K _ _)).1 h

/-! ## weakening of terms -/

def wk {Γ : List E.Obj} {B : E.Obj} : {A : E.Obj} → Tm E Γ A → Tm E (B :: Γ) A
  | _, .var i => .var (.s i)
  | _, .ap f t => .ap f (wk t)
  | _, .pr t u => .pr (wk t) (wk u)
  | _, .cst a => .cst a

theorem eval_wk {Γ : List E.Obj} {B : E.Obj} (b : E.Hom E.one B) (ρ : Env E Γ) :
    {A : E.Obj} → (t : Tm E Γ A) → eval E (wk E (B := B) t) (b, ρ) = eval E t ρ
  | _, .var _ => rfl
  | _, .ap f t => by
      show E.comp f (eval E (wk E t) (b, ρ)) = E.comp f (eval E t ρ)
      rw [eval_wk b ρ t]
  | _, .pr t u => by
      show E.pair (eval E (wk E t) (b, ρ)) (eval E (wk E u) (b, ρ)) = E.pair (eval E t ρ) (eval E u ρ)
      rw [eval_wk b ρ t, eval_wk b ρ u]
  | _, .cst _ => rfl

/-! ## the translation -/

/-- a variable: its graph and its term -/
structure Slot (Γ : List E.Obj) where
  G : Gr E
  t : Tm E Γ G.X

/-- the chosen largest bisimulation -/
def Lc (K : CP.Classical') (G H : Gr E) : E.Hom E.one (P E (E.prod G.X H.X)) :=
  K.ch (fun L => IsBis G H L ∧ ∀ x y, Mem E (E.pair x y) L ↔ EqvR G H x y) (largest E K G H)

theorem Lc_spec (K : CP.Classical') (G H : Gr E) (x : E.Hom E.one G.X) (y : E.Hom E.one H.X) :
    Mem E (E.pair x y) (Lc E K G H) ↔ EqvR G H x y :=
  (K.ch_spec (fun L => IsBis G H L ∧ ∀ x y, Mem E (E.pair x y) L ↔ EqvR G H x y) (largest E K G H)).2 x y

def liftS {Γ : List E.Obj} (G : Gr E) (σ : Nat → Slot E Γ) : Nat → Slot E (G.X :: Γ)
  | 0 => ⟨G, .var .z⟩
  | n + 1 => ⟨(σ n).G, wk E (σ n).t⟩

def tr (K : CP.Classical') : KP.D0 → {Γ : List E.Obj} → (Nat → Slot E Γ) → Fm E Γ
  | .mem i j, _, σ => .ex (σ j).G.X (.and (edgeT E (σ j).G (.var .z) (wk E (σ j).t))
      (memT E (.pr (wk E (σ i).t) (.var .z)) (.cst (Lc E K (σ i).G (σ j).G))))
  | .eq i j, _, σ => memT E (.pr (σ i).t (σ j).t) (.cst (Lc E K (σ i).G (σ j).G))
  | .bot, _, _ => .bot
  | .and a b, _, σ => .and (tr K a σ) (tr K b σ)
  | .or a b, _, σ => .or (tr K a σ) (tr K b σ)
  | .imp a b, _, σ => .imp (tr K a σ) (tr K b σ)
  | .ball n a, _, σ => .all (σ n).G.X (.imp (edgeT E (σ n).G (.var .z) (wk E (σ n).t)) (tr K a (liftS E (σ n).G σ)))
  | .bex n a, _, σ => .ex (σ n).G.X (.and (edgeT E (σ n).G (.var .z) (wk E (σ n).t)) (tr K a (liftS E (σ n).G σ)))

/-- the nodes named by the slots in an environment -/
def nodes {Γ : List E.Obj} (σ : Nat → Slot E Γ) (ρ : Env E Γ) : Nat → Nd E := fun i => ⟨(σ i).G, eval E (σ i).t ρ⟩

theorem nodes_lift (K : CP.Classical') {Γ : List E.Obj} (G : Gr E) (σ : Nat → Slot E Γ) (ρ : Env E Γ)
    (y : E.Hom E.one G.X) : ∀ k, Eqv E (nodes E (liftS E G σ) (y, ρ) k) (consN E ⟨G, y⟩ (nodes E σ ρ) k)
  | 0 => eqv_refl E K _ _
  | k + 1 => by
      show EqvR (σ k).G (σ k).G (eval E (wk E (σ k).t) (y, ρ)) (eval E (σ k).t ρ)
      rw [eval_wk]
      exact eqv_refl E K _ _

theorem tr_ok (K : CP.Classical') : (φ : KP.D0) → {Γ : List E.Obj} → (σ : Nat → Slot E Γ) → (ρ : Env E Γ) →
    (semE E (tr E K φ σ) ρ ↔ satN E φ (nodes E σ ρ))
  | .mem i j, _, σ, ρ => ⟨fun ⟨y, h1, h2⟩ => by
        have h1' : Edge E (σ j).G y (eval E (wk E (σ j).t) (y, ρ)) := h1
        have h2' : Mem E (E.pair (eval E (wk E (σ i).t) (y, ρ)) y) (Lc E K (σ i).G (σ j).G) := h2
        rw [eval_wk] at h1' h2'
        exact ⟨y, h1', (Lc_spec E K _ _ _ _).1 h2'⟩,
      fun ⟨y, h1, h2⟩ => by
        have h1' : Edge E (σ j).G y (eval E (wk E (σ j).t) (y, ρ)) := by rw [eval_wk]; exact h1
        have h2' : Mem E (E.pair (eval E (wk E (σ i).t) (y, ρ)) y) (Lc E K (σ i).G (σ j).G) := by
          rw [eval_wk]; exact (Lc_spec E K _ _ _ _).2 h2
        exact ⟨y, h1', h2'⟩⟩
  | .eq i j, _, σ, ρ => Lc_spec E K _ _ _ _
  | .bot, _, _, _ => Iff.rfl
  | .and a b, _, σ, ρ => ⟨fun ⟨x, y⟩ => ⟨(tr_ok K a σ ρ).1 x, (tr_ok K b σ ρ).1 y⟩,
      fun ⟨x, y⟩ => ⟨(tr_ok K a σ ρ).2 x, (tr_ok K b σ ρ).2 y⟩⟩
  | .or a b, _, σ, ρ => ⟨fun o => o.elim (fun x => .inl ((tr_ok K a σ ρ).1 x)) (fun y => .inr ((tr_ok K b σ ρ).1 y)),
      fun o => o.elim (fun x => .inl ((tr_ok K a σ ρ).2 x)) (fun y => .inr ((tr_ok K b σ ρ).2 y))⟩
  | .imp a b, _, σ, ρ => ⟨fun f x => (tr_ok K b σ ρ).1 (f ((tr_ok K a σ ρ).2 x)),
      fun f x => (tr_ok K b σ ρ).2 (f ((tr_ok K a σ ρ).1 x))⟩
  | .ball n a, _, σ, ρ =>
    ⟨fun f d ⟨y, hy, ed⟩ =>
      have hy' : Edge E (σ n).G y (eval E (wk E (σ n).t) (y, ρ)) := by rw [eval_wk]; exact hy
      have s := (tr_ok K a (liftS E (σ n).G σ) (y, ρ)).1 (f y hy')
      have s' := (satN_resp E K a (nodes_lift E K (σ n).G σ ρ y)).1 s
      satN_cons E K a (eqv_symm E K ed) _ s',
     fun f y hy =>
      have hy' : Edge E (σ n).G y (eval E (σ n).t ρ) := by
        have h : Edge E (σ n).G y (eval E (wk E (σ n).t) (y, ρ)) := hy
        rw [eval_wk] at h; exact h
      (tr_ok K a (liftS E (σ n).G σ) (y, ρ)).2 ((satN_resp E K a (nodes_lift E K (σ n).G σ ρ y)).2
        (f ⟨(σ n).G, y⟩ ⟨y, hy', eqv_refl E K _ _⟩))⟩
  | .bex n a, _, σ, ρ =>
    ⟨fun ⟨y, hy, s⟩ =>
      have hy' : Edge E (σ n).G y (eval E (σ n).t ρ) := by
        have h : Edge E (σ n).G y (eval E (wk E (σ n).t) (y, ρ)) := hy
        rw [eval_wk] at h; exact h
      ⟨⟨(σ n).G, y⟩, ⟨y, hy', eqv_refl E K _ _⟩,
        (satN_resp E K a (nodes_lift E K (σ n).G σ ρ y)).1 ((tr_ok K a (liftS E (σ n).G σ) (y, ρ)).1 s)⟩,
     fun ⟨d, ⟨y, hy, ed⟩, s⟩ =>
      have s' := satN_cons E K a ed _ s
      have hy' : Edge E (σ n).G y (eval E (wk E (σ n).t) (y, ρ)) := by rw [eval_wk]; exact hy
      ⟨y, hy', (tr_ok K a (liftS E (σ n).G σ) (y, ρ)).2 ((satN_resp E K a (nodes_lift E K (σ n).G σ ρ y)).2 s')⟩⟩

/-- Δ₀-separation -/
theorem separation (K : CP.Classical') (φ : KP.D0) (ρ : Nat → Nd E) (a : Nd E) :
    ∃ c : Nd E, (∀ d, MemN E d c ↔ MemN E d a ∧ satN E φ (consN E d ρ)) ∧ (WFG E a.G → WFG E c.G) := by
  let σ : Nat → Slot E [a.G.X] := fun i => match i with
    | 0 => ⟨a.G, .var .z⟩
    | k + 1 => ⟨(ρ k).G, .cst (ρ k).x⟩
  match comprE E K (Γ := []) (A := a.G.X) (.and (edgeT E a.G (.var .z) (.cst a.x)) (tr E K φ σ)) () with
  | ⟨S, hS⟩ =>
  match collect E K a.G S with
  | ⟨c, hc, wc⟩ =>
  have nd : ∀ y k, Eqv E (nodes E σ (y, ()) k) (consN E ⟨a.G, y⟩ ρ k) := fun y k => match k with
    | 0 => eqv_refl E K _ _
    | _ + 1 => eqv_refl E K _ _
  refine ⟨c, fun d => (hc d).trans ⟨fun ⟨y, hy, ed⟩ => ?_, fun ⟨⟨y, hy, ed⟩, s⟩ => ?_⟩, wc⟩
  · have h := (hS y).1 hy
    have s := (satN_resp E K φ (nd y)).1 ((tr_ok E K φ σ (y, ())).1 h.2)
    exact ⟨⟨y, h.1, ed⟩, satN_cons E K φ (eqv_symm E K ed) ρ s⟩
  · have s' := satN_cons E K φ ed ρ s
    exact ⟨y, (hS y).2 ⟨hy, (tr_ok E K φ σ (y, ())).2 ((satN_resp E K φ (nd y)).2 s')⟩, ed⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.satN_resp
#print axioms Found.ETB.ETCS.satN_cons
#print axioms Found.ETB.ETCS.eval_wk
#print axioms Found.ETB.ETCS.Lc_spec
#print axioms Found.ETB.ETCS.nodes_lift
#print axioms Found.ETB.ETCS.tr_ok
#print axioms Found.ETB.ETCS.separation
#print axioms Found.ETB.ETCS.eqv_r
