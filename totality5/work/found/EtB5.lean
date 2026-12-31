/-
  T209 (Lawvere–Mitchell), direction B, part 5. found/EtB5 — graphs in an
  ETCS model and bisimulation:
  * a graph is an object X with an internal edge relation R : X × X → Ω;
    a node of a graph is a candidate set; its members are the nodes below;
  * a bisimulation between two graphs is a point of P(X × Y) (internal),
    two nodes are equivalent when a bisimulation relates them;
  * equivalence is reflexive (diagonal), symmetric (transpose) and
    transitive (composite), membership respects it, the largest
    bisimulation is internal, and extensionality holds.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB4

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

structure Gr where
  X : E.Obj
  R : E.Hom (E.prod X X) E.Ω

def Edge (G : Gr E) (y x : E.Hom E.one G.X) : Prop := E.comp G.R (E.pair y x) = E.tru

def memT {Γ : List E.Obj} {A : E.Obj} (a : Tm E Γ A) (s : Tm E Γ (P E A)) : Fm E Γ := .tr (.ap E.ev (.pr s a))

def edgeT (G : Gr E) {Γ : List E.Obj} (a b : Tm E Γ G.X) : Fm E Γ := .tr (.ap G.R (.pr a b))

section B

variable {E} (G H : Gr E)

/-- B is a bisimulation (B = variable 0) -/
def bisF {Γ : List E.Obj} : Fm E (P E (E.prod G.X H.X) :: Γ) :=
  .all G.X (.all H.X (.imp (memT E (.pr (.var (.s .z)) (.var .z)) (.var (.s (.s .z))))
    (.and (.all G.X (.imp (edgeT E G (.var .z) (.var (.s (.s .z))))
        (.ex H.X (.and (edgeT E H (.var .z) (.var (.s (.s .z))))
          (memT E (.pr (.var (.s .z)) (.var .z)) (.var (.s (.s (.s (.s .z))))))))))
      (.all H.X (.imp (edgeT E H (.var .z) (.var (.s .z)))
        (.ex G.X (.and (edgeT E G (.var .z) (.var (.s (.s (.s .z)))))
          (memT E (.pr (.var .z) (.var (.s .z))) (.var (.s (.s (.s (.s .z)))))))))))))

def IsBis (B : E.Hom E.one (P E (E.prod G.X H.X))) : Prop :=
  ∀ x y, Mem E (E.pair x y) B →
    (∀ x', Edge E G x' x → ∃ y', Edge E H y' y ∧ Mem E (E.pair x' y') B) ∧
    (∀ y', Edge E H y' y → ∃ x', Edge E G x' x ∧ Mem E (E.pair x' y') B)

theorem bisF_iff {Γ : List E.Obj} (B : E.Hom E.one (P E (E.prod G.X H.X))) (ρ : Env E Γ) :
    semE E (bisF G H) (B, ρ) ↔ IsBis G H B := Iff.rfl

def EqvR (x : E.Hom E.one G.X) (y : E.Hom E.one H.X) : Prop :=
  ∃ B, IsBis G H B ∧ Mem E (E.pair x y) B

end B

theorem mem_pair_iff {A B : E.Obj} {Q : E.Hom E.one (E.prod A B) → Prop} {s : E.Hom E.one (P E (E.prod A B))}
    (h : ∀ w, Mem E w s ↔ Q w) (x : E.Hom E.one A) (y : E.Hom E.one B) : Mem E (E.pair x y) s ↔ Q (E.pair x y) := h _

/-- the diagonal is a bisimulation -/
theorem eqv_refl (K : CP.Classical') (G : Gr E) (x : E.Hom E.one G.X) : EqvR G G x x :=
  match comprE E K (Γ := []) (A := E.prod G.X G.X) (.eq (.ap E.p1 (.var .z)) (.ap E.p2 (.var .z))) () with
  | ⟨Δ, hΔ⟩ =>
    have dia : ∀ a b, Mem E (E.pair a b) Δ ↔ a = b := fun a b => (hΔ _).trans (by
      show E.comp E.p1 (E.pair a b) = E.comp E.p2 (E.pair a b) ↔ a = b
      rw [E.p1_pair, E.p2_pair])
    ⟨Δ, fun a b hab => have e := (dia a b).1 hab
      ⟨fun a' ha' => ⟨a', by rw [← e]; exact ha', (dia a' a').2 rfl⟩,
       fun b' hb' => ⟨b', by rw [e]; exact hb', (dia b' b').2 rfl⟩⟩, (dia x x).2 rfl⟩

/-- the transpose of a bisimulation -/
theorem eqv_symm (K : CP.Classical') {G H : Gr E} {x : E.Hom E.one G.X} {y : E.Hom E.one H.X} (h : EqvR G H x y) :
    EqvR H G y x :=
  match h with
  | ⟨B, hB, hxy⟩ =>
  match comprE E K (Γ := []) (A := E.prod H.X G.X) (memT E (.pr (.ap E.p2 (.var .z)) (.ap E.p1 (.var .z))) (.cst B)) () with
  | ⟨T, hT⟩ =>
    have tr : ∀ b a, Mem E (E.pair b a) T ↔ Mem E (E.pair a b) B := fun b a => (hT _).trans (by
      show E.comp E.ev (E.pair B (E.pair (E.comp E.p2 (E.pair b a)) (E.comp E.p1 (E.pair b a)))) = E.tru ↔ _
      rw [E.p1_pair, E.p2_pair]; exact Iff.rfl)
    ⟨T, fun b a hba => match hB a b ((tr b a).1 hba) with
      | ⟨f, g⟩ => ⟨fun b' hb' => match g b' hb' with
          | ⟨a', ha', m⟩ => ⟨a', ha', (tr b' a').2 m⟩,
        fun a' ha' => match f a' ha' with
          | ⟨b', hb', m⟩ => ⟨b', hb', (tr b' a').2 m⟩⟩, (tr y x).2 hxy⟩

/-- the composite of two bisimulations -/
theorem eqv_trans (K : CP.Classical') {G H L : Gr E} {x : E.Hom E.one G.X} {y : E.Hom E.one H.X} {z : E.Hom E.one L.X}
    (h1 : EqvR G H x y) (h2 : EqvR H L y z) : EqvR G L x z :=
  match h1, h2 with
  | ⟨B1, hB1, m1⟩, ⟨B2, hB2, m2⟩ =>
  match comprE E K (Γ := []) (A := E.prod G.X L.X) (.ex H.X (.and
      (memT E (.pr (.ap E.p1 (.var (.s .z))) (.var .z)) (.cst B1))
      (memT E (.pr (.var .z) (.ap E.p2 (.var (.s .z)))) (.cst B2)))) () with
  | ⟨C, hC⟩ =>
    have cm : ∀ a c, Mem E (E.pair a c) C ↔ ∃ b, Mem E (E.pair a b) B1 ∧ Mem E (E.pair b c) B2 := fun a c =>
      (hC _).trans (by
        show (∃ b, E.comp E.ev (E.pair B1 (E.pair (E.comp E.p1 (E.pair a c)) b)) = E.tru ∧
          E.comp E.ev (E.pair B2 (E.pair b (E.comp E.p2 (E.pair a c)))) = E.tru) ↔ _
        rw [E.p1_pair, E.p2_pair]; exact Iff.rfl)
    ⟨C, fun a c hac => match (cm a c).1 hac with
      | ⟨b, mab, mbc⟩ => match hB1 a b mab, hB2 b c mbc with
        | ⟨f1, g1⟩, ⟨f2, g2⟩ =>
          ⟨fun a' ha' => match f1 a' ha' with
            | ⟨b', hb', mab'⟩ => match f2 b' hb' with
              | ⟨c', hc', mbc'⟩ => ⟨c', hc', (cm a' c').2 ⟨b', mab', mbc'⟩⟩,
           fun c' hc' => match g2 c' hc' with
            | ⟨b', hb', mbc'⟩ => match g1 b' hb' with
              | ⟨a', ha', mab'⟩ => ⟨a', ha', (cm a' c').2 ⟨b', mab', mbc'⟩⟩⟩,
     (cm x z).2 ⟨y, m1, m2⟩⟩

/-- the largest bisimulation is internal and is a bisimulation -/
theorem largest (K : CP.Classical') (G H : Gr E) :
    ∃ L, IsBis G H L ∧ ∀ x y, Mem E (E.pair x y) L ↔ EqvR G H x y :=
  match comprE E K (Γ := []) (A := E.prod G.X H.X) (.ex (P E (E.prod G.X H.X)) (.and (bisF G H) (memT E (.var (.s .z)) (.var .z)))) () with
  | ⟨L, hL⟩ =>
    have lm : ∀ w, Mem E w L ↔ ∃ B, IsBis G H B ∧ Mem E w B := fun w => hL w
    ⟨L, fun x y hxy => match (lm _).1 hxy with
      | ⟨B, hB, m⟩ => match hB x y m with
        | ⟨f, g⟩ => ⟨fun x' hx' => match f x' hx' with
            | ⟨y', hy', m'⟩ => ⟨y', hy', (lm _).2 ⟨B, hB, m'⟩⟩,
          fun y' hy' => match g y' hy' with
            | ⟨x', hx', m'⟩ => ⟨x', hx', (lm _).2 ⟨B, hB, m'⟩⟩⟩,
     fun _ _ => lm _⟩

/-! ## nodes: the candidate sets -/

structure Nd where
  G : Gr E
  x : E.Hom E.one G.X

def Eqv (a b : Nd E) : Prop := EqvR a.G b.G a.x b.x

def MemN (a b : Nd E) : Prop := ∃ y, Edge E b.G y b.x ∧ Eqv E a ⟨b.G, y⟩

theorem memN_l (K : CP.Classical') {a a' b : Nd E} (e : Eqv E a a') (h : MemN E a b) : MemN E a' b :=
  match h with
  | ⟨y, hy, ha⟩ => ⟨y, hy, eqv_trans E K (eqv_symm E K e) ha⟩

theorem memN_r (K : CP.Classical') {a b b' : Nd E} (e : Eqv E b b') (h : MemN E a b) : MemN E a b' :=
  match h, e with
  | ⟨y, hy, ha⟩, ⟨B, hB, m⟩ => match (hB b.x b'.x m).1 y hy with
    | ⟨y', hy', m'⟩ => ⟨y', hy', eqv_trans E K ha ⟨B, hB, m'⟩⟩

/-- extensionality -/
theorem ext (K : CP.Classical') {a b : Nd E} (h : ∀ c, MemN E c a ↔ MemN E c b) : Eqv E a b :=
  match largest E K a.G b.G with
  | ⟨L, hL, hLm⟩ =>
  match comprE E K (Γ := []) (A := E.prod a.G.X b.G.X)
      (.or (memT E (.var .z) (.cst L)) (.eq (.var .z) (.cst (E.pair a.x b.x)))) () with
  | ⟨U, hU⟩ =>
    have um : ∀ w, Mem E w U ↔ Mem E w L ∨ w = E.pair a.x b.x := fun w => hU w
    ⟨U, fun x y hxy => (um _).1 hxy |>.elim
      (fun hl => match hL x y hl with
        | ⟨f, g⟩ => ⟨fun x' hx' => match f x' hx' with
            | ⟨y', hy', m⟩ => ⟨y', hy', (um _).2 (.inl m)⟩,
          fun y' hy' => match g y' hy' with
            | ⟨x', hx', m⟩ => ⟨x', hx', (um _).2 (.inl m)⟩⟩)
      (fun e =>
        have ex : x = a.x := by rw [← E.p1_pair x y, e, E.p1_pair]
        have ey : y = b.x := by rw [← E.p2_pair x y, e, E.p2_pair]
        ⟨fun x' hx' => match (h ⟨a.G, x'⟩).1 ⟨x', by rw [← ex]; exact hx', eqv_refl E K a.G x'⟩ with
          | ⟨y', hy', e'⟩ => ⟨y', by rw [ey]; exact hy', (um _).2 (.inl ((hLm x' y').2 e'))⟩,
         fun y' hy' => match (h ⟨b.G, y'⟩).2 ⟨y', by rw [← ey]; exact hy', eqv_refl E K b.G y'⟩ with
          | ⟨x', hx', e'⟩ => ⟨x', by rw [ex]; exact hx', (um _).2 (.inl ((hLm x' y').2 (eqv_symm E K e')))⟩⟩),
     (um _).2 (.inr rfl)⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.bisF_iff
#print axioms Found.ETB.ETCS.eqv_refl
#print axioms Found.ETB.ETCS.eqv_symm
#print axioms Found.ETB.ETCS.eqv_trans
#print axioms Found.ETB.ETCS.largest
#print axioms Found.ETB.ETCS.memN_l
#print axioms Found.ETB.ETCS.memN_r
#print axioms Found.ETB.ETCS.ext
#print axioms Found.ETB.ETCS.mem_pair_iff
