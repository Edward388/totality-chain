/-
  T68. found/Linear — intuitionistic linear logic as a condition.

  * Sequent calculus for intuitionistic linear logic (⊗, 1, ⊸, &, ⊕, 0, !)
    with list contexts and an explicit permutation rule.
  * Models: commutative residuated lattices with an exponential `!`
    (the poset shadow of a symmetric monoidal closed category with a
    comonad).  Soundness of the calculus.
  * Condition: a residuated lattice with weakening and contraction is a
    Heyting algebra (⊗ = ∧, ⊸ = →); conversely every Heyting algebra is a
    model with ! = id, so linear derivations erase to intuitionistic truths.
  * Girard: the co-Kleisli order a ≤! b :⟺ !a ≤ b of any model is a Heyting
    algebra with a → b := !a ⊸ b, a ∨ b := !a ⊕ !b (Seely); so every
    intuitionistic theorem is valid under the Girard translation.
  * Separation: Łukasiewicz three-valued algebra refutes contraction p ⊸ p ⊗ p.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Minimal


universe u

namespace Found

namespace Lin

inductive LForm where
  | var : Nat → LForm
  | one : LForm
  | zero : LForm
  | tens : LForm → LForm → LForm
  | lolli : LForm → LForm → LForm
  | wth : LForm → LForm → LForm
  | pls : LForm → LForm → LForm
  | bang : LForm → LForm

inductive Perm : List LForm → List LForm → Prop where
  | nil : Perm [] []
  | cons (x : LForm) {l₁ l₂ : List LForm} : Perm l₁ l₂ → Perm (x :: l₁) (x :: l₂)
  | swap (x y : LForm) (l : List LForm) : Perm (x :: y :: l) (y :: x :: l)
  | trans {l₁ l₂ l₃ : List LForm} : Perm l₁ l₂ → Perm l₂ l₃ → Perm l₁ l₃

inductive LD : List LForm → LForm → Prop where
  | ax (a : LForm) : LD [a] a
  | perm {Γ Δ c} : Perm Γ Δ → LD Γ c → LD Δ c
  | cut {Γ Δ a c} : LD Γ a → LD (a :: Δ) c → LD (Γ ++ Δ) c
  | tensR {Γ Δ a b} : LD Γ a → LD Δ b → LD (Γ ++ Δ) (.tens a b)
  | tensL {Γ a b c} : LD (a :: b :: Γ) c → LD (.tens a b :: Γ) c
  | oneR : LD [] .one
  | oneL {Γ c} : LD Γ c → LD (.one :: Γ) c
  | lolliR {Γ a b} : LD (a :: Γ) b → LD Γ (.lolli a b)
  | lolliL {Γ Δ a b c} : LD Γ a → LD (b :: Δ) c → LD (.lolli a b :: (Γ ++ Δ)) c
  | wthR {Γ a b} : LD Γ a → LD Γ b → LD Γ (.wth a b)
  | wthL1 {Γ a b c} : LD (a :: Γ) c → LD (.wth a b :: Γ) c
  | wthL2 {Γ a b c} : LD (b :: Γ) c → LD (.wth a b :: Γ) c
  | plsR1 {Γ a b} : LD Γ a → LD Γ (.pls a b)
  | plsR2 {Γ a b} : LD Γ b → LD Γ (.pls a b)
  | plsL {Γ a b c} : LD (a :: Γ) c → LD (b :: Γ) c → LD (.pls a b :: Γ) c
  | zeroL {Γ c} : LD (.zero :: Γ) c
  | derel {Γ a c} : LD (a :: Γ) c → LD (.bang a :: Γ) c
  | weak {Γ a c} : LD Γ c → LD (.bang a :: Γ) c
  | contr {Γ a c} : LD (.bang a :: .bang a :: Γ) c → LD (.bang a :: Γ) c
  | prom {Γ : List LForm} {a : LForm} : LD (Γ.map .bang) a → LD (Γ.map .bang) (.bang a)

/-! ## Models: commutative residuated lattices with an exponential -/

structure CRL where
  car : Type u
  le : car → car → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  one : car
  tens : car → car → car
  lolli : car → car → car
  wth : car → car → car
  pls : car → car → car
  zero : car
  bang : car → car
  tens_mono : ∀ {a a' b b'}, le a a' → le b b' → le (tens a b) (tens a' b')
  tens_comm : ∀ a b, le (tens a b) (tens b a)
  assoc1 : ∀ a b c, le (tens (tens a b) c) (tens a (tens b c))
  assoc2 : ∀ a b c, le (tens a (tens b c)) (tens (tens a b) c)
  unit1 : ∀ a, le (tens one a) a
  unit2 : ∀ a, le a (tens one a)
  adj : ∀ {a b c}, le (tens a b) c ↔ le b (lolli a c)
  wth_l : ∀ a b, le (wth a b) a
  wth_r : ∀ a b, le (wth a b) b
  wth_univ : ∀ {a b c}, le c a → le c b → le c (wth a b)
  pls_l : ∀ a b, le a (pls a b)
  pls_r : ∀ a b, le b (pls a b)
  pls_univ : ∀ {a b c}, le a c → le b c → le (pls a b) c
  zero_le : ∀ a, le zero a
  bang_le : ∀ a, le (bang a) a
  bang_unit : ∀ a, le (bang a) one
  bang_dup : ∀ a, le (bang a) (tens (bang a) (bang a))

namespace CRL
variable (M : CRL)

def ctx : List M.car → M.car
  | [] => M.one
  | a :: l => M.tens a (ctx l)

/-- promotion: a product of banged elements below `a` is below `!a` -/
def PromOK : Prop := ∀ (l : List M.car) (a : M.car), M.le (M.ctx (l.map M.bang)) a →
  M.le (M.ctx (l.map M.bang)) (M.bang a)

theorem ev (a b : M.car) : M.le (M.tens (M.lolli a b) a) b :=
  M.le_trans (M.tens_comm _ _) (M.adj.mpr (M.le_refl _))

theorem swap (x y g : M.car) : M.le (M.tens x (M.tens y g)) (M.tens y (M.tens x g)) :=
  M.le_trans (M.assoc2 _ _ _) (M.le_trans (M.tens_mono (M.tens_comm x y) (M.le_refl g)) (M.assoc1 _ _ _))

theorem ctx_append : (l₁ l₂ : List M.car) →
    M.le (M.ctx (l₁ ++ l₂)) (M.tens (M.ctx l₁) (M.ctx l₂))
  | [], _ => M.unit2 _
  | a :: l, l₂ => M.le_trans (M.tens_mono (M.le_refl a) (ctx_append l l₂)) (M.assoc2 _ _ _)

end CRL

section Sound
variable (M : CRL) (v : Nat → M.car)

def interp : LForm → M.car
  | .var n => v n
  | .one => M.one
  | .zero => M.zero
  | .tens a b => M.tens (interp a) (interp b)
  | .lolli a b => M.lolli (interp a) (interp b)
  | .wth a b => M.wth (interp a) (interp b)
  | .pls a b => M.pls (interp a) (interp b)
  | .bang a => M.bang (interp a)

def cI (Γ : List LForm) : M.car := M.ctx (Γ.map (interp M v))

theorem perm_le {Γ Δ : List LForm} (p : Perm Γ Δ) : M.le (cI M v Γ) (cI M v Δ) := by
  induction p with
  | nil => exact M.le_refl _
  | cons x _ ih => exact M.tens_mono (M.le_refl _) ih
  | swap x y l => exact M.swap _ _ _
  | trans _ _ ih₁ ih₂ => exact M.le_trans ih₁ ih₂

theorem perm_ge {Γ Δ : List LForm} (p : Perm Γ Δ) : M.le (cI M v Δ) (cI M v Γ) := by
  induction p with
  | nil => exact M.le_refl _
  | cons x _ ih => exact M.tens_mono (M.le_refl _) ih
  | swap x y l => exact M.swap _ _ _
  | trans _ _ ih₁ ih₂ => exact M.le_trans ih₂ ih₁

theorem cI_append (Γ Δ : List LForm) :
    M.le (cI M v (Γ ++ Δ)) (M.tens (cI M v Γ) (cI M v Δ)) := by
  have e : (Γ ++ Δ).map (interp M v) = Γ.map (interp M v) ++ Δ.map (interp M v) :=
    map_append_eq Γ Δ
  unfold cI
  rw [e]
  exact M.ctx_append _ _
where
  map_append_eq : (Γ Δ : List LForm) →
      (Γ ++ Δ).map (interp M v) = Γ.map (interp M v) ++ Δ.map (interp M v)
    | [], _ => rfl
    | a :: l, Δ => congrArg (List.cons (interp M v a)) (map_append_eq l Δ)

theorem cI_map_bang (Γ : List LForm) :
    cI M v (Γ.map .bang) = M.ctx ((Γ.map (interp M v)).map M.bang) := by
  induction Γ with
  | nil => rfl
  | cons a l ih => exact congrArg (M.tens (M.bang (interp M v a))) ih

/-- soundness of linear sequents: ⊗Γ ≤ c -/
theorem soundness (hP : M.PromOK) {Γ : List LForm} {c : LForm} (d : LD Γ c) :
    M.le (cI M v Γ) (interp M v c) := by
  induction d with
  | ax a => exact M.le_trans (M.tens_comm _ _) (M.unit1 _)
  | perm p _ ih => exact M.le_trans (perm_ge M v p) ih
  | cut _ _ ih₁ ih₂ => exact M.le_trans (cI_append M v _ _) (M.le_trans (M.tens_mono ih₁ (M.le_refl _)) ih₂)
  | tensR _ _ ih₁ ih₂ => exact M.le_trans (cI_append M v _ _) (M.tens_mono ih₁ ih₂)
  | tensL _ ih => exact M.le_trans (M.assoc1 _ _ _) ih
  | oneR => exact M.le_refl _
  | oneL _ ih => exact M.le_trans (M.unit1 _) ih
  | lolliR _ ih => exact M.adj.mp ih
  | lolliL _ _ ih₁ ih₂ =>
    exact M.le_trans (M.tens_mono (M.le_refl _) (cI_append M v _ _))
      (M.le_trans (M.assoc2 _ _ _)
      (M.le_trans (M.tens_mono (M.le_trans (M.tens_mono (M.le_refl _) ih₁) (M.ev _ _)) (M.le_refl _)) ih₂))
  | wthR _ _ ih₁ ih₂ => exact M.wth_univ ih₁ ih₂
  | wthL1 _ ih => exact M.le_trans (M.tens_mono (M.wth_l _ _) (M.le_refl _)) ih
  | wthL2 _ ih => exact M.le_trans (M.tens_mono (M.wth_r _ _) (M.le_refl _)) ih
  | plsR1 _ ih => exact M.le_trans ih (M.pls_l _ _)
  | plsR2 _ ih => exact M.le_trans ih (M.pls_r _ _)
  | plsL _ _ ih₁ ih₂ =>
    exact M.le_trans (M.tens_comm _ _) (M.adj.mpr (M.pls_univ
      (M.adj.mp (M.le_trans (M.tens_comm _ _) ih₁)) (M.adj.mp (M.le_trans (M.tens_comm _ _) ih₂))))
  | zeroL => exact M.le_trans (M.tens_comm _ _) (M.adj.mpr (M.zero_le _))
  | derel _ ih => exact M.le_trans (M.tens_mono (M.bang_le _) (M.le_refl _)) ih
  | weak _ ih => exact M.le_trans (M.tens_mono (M.bang_unit _) (M.le_refl _)) (M.le_trans (M.unit1 _) ih)
  | contr _ ih =>
    exact M.le_trans (M.tens_mono (M.bang_dup _) (M.le_refl _)) (M.le_trans (M.assoc1 _ _ _) ih)
  | @prom Γ _ _ ih =>
    exact (cI_map_bang M v Γ) ▸ hP _ _ ((cI_map_bang M v Γ) ▸ ih)

end Sound

/-! ## Condition: weakening + contraction turn a model into a Heyting algebra -/

section ToHA
variable (M : CRL) (wk : ∀ a b, M.le (M.tens a b) a) (ct : ∀ a, M.le a (M.tens a a))

include wk in
theorem tens_le_wth (a b : M.car) : M.le (M.tens a b) (M.wth a b) :=
  M.wth_univ (wk a b) (M.le_trans (M.tens_comm a b) (wk b a))

include ct in
theorem wth_le_tens (a b : M.car) : M.le (M.wth a b) (M.tens a b) :=
  M.le_trans (ct _) (M.tens_mono (M.wth_l a b) (M.wth_r a b))

include wk ct in
/-- with weakening and contraction, a residuated lattice is a Heyting algebra -/
def toHA : HA.{u} where
  car := M.car
  le := M.le
  le_refl := M.le_refl
  le_trans := M.le_trans
  top := M.one
  bot := M.zero
  meet := M.wth
  join := M.pls
  imp := M.lolli
  le_top a := M.le_trans (M.unit2 a) (wk _ _)
  bot_le := M.zero_le
  meet_l := M.wth_l
  meet_r := M.wth_r
  meet_univ := M.wth_univ
  join_l := M.pls_l
  join_r := M.pls_r
  join_univ := M.pls_univ
  imp_adj := ⟨fun h => M.adj.mp (M.le_trans (M.tens_comm _ _) (M.le_trans (tens_le_wth M wk _ _) h)),
              fun h => M.le_trans (wth_le_tens M ct _ _) (M.le_trans (M.tens_comm _ _) (M.adj.mpr h))⟩

end ToHA

/-- every Heyting algebra is a linear model with ⊗ = ∧ and ! = id -/
def ofHA (H : HA.{u}) : CRL.{u} where
  car := H.car
  le := H.le
  le_refl := H.le_refl
  le_trans := H.le_trans
  one := H.top
  tens := H.meet
  lolli := H.imp
  wth := H.meet
  pls := H.join
  zero := H.bot
  bang a := a
  tens_mono h k := H.meet_univ (H.le_trans (H.meet_l _ _) h) (H.le_trans (H.meet_r _ _) k)
  tens_comm _ _ := H.meet_univ (H.meet_r _ _) (H.meet_l _ _)
  assoc1 _ _ _ := H.meet_univ (H.le_trans (H.meet_l _ _) (H.meet_l _ _))
    (H.meet_univ (H.le_trans (H.meet_l _ _) (H.meet_r _ _)) (H.meet_r _ _))
  assoc2 _ _ _ := H.meet_univ (H.meet_univ (H.meet_l _ _) (H.le_trans (H.meet_r _ _) (H.meet_l _ _)))
    (H.le_trans (H.meet_r _ _) (H.meet_r _ _))
  unit1 _ := H.meet_r _ _
  unit2 a := H.meet_univ (H.le_top a) (H.le_refl a)
  adj := ⟨fun h => H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) h),
          fun h => H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.imp_adj.mpr h)⟩
  wth_l := H.meet_l
  wth_r := H.meet_r
  wth_univ := H.meet_univ
  pls_l := H.join_l
  pls_r := H.join_r
  pls_univ := H.join_univ
  zero_le := H.bot_le
  bang_le a := H.le_refl a
  bang_unit a := H.le_top a
  bang_dup a := H.meet_univ (H.le_refl a) (H.le_refl a)

theorem ofHA_prom (H : HA.{u}) : (ofHA H).PromOK := fun _ _ h => h

/-! ## Girard: the co-Kleisli order of `!` is a Heyting algebra -/

section Girard
variable (M : CRL) (hP : M.PromOK)

include hP in
theorem bang_mono {a b : M.car} (h : M.le (M.bang a) b) : M.le (M.bang a) (M.bang b) :=
  M.le_trans (M.le_trans (M.unit2 _) (M.tens_comm _ _))
    (hP [a] b (M.le_trans (M.le_trans (M.tens_comm _ _) (M.unit1 _)) h))

include hP in
theorem seely1 (c a : M.car) : M.le (M.tens (M.bang c) (M.bang a)) (M.bang (M.wth c a)) := by
  have k : M.le (M.ctx ([c, a].map M.bang)) (M.wth c a) :=
    M.wth_univ
      (M.le_trans (M.tens_mono (M.bang_le c) (M.le_trans (M.tens_mono (M.bang_unit a) (M.le_refl _)) (M.unit1 _)))
        (M.le_trans (M.tens_comm _ _) (M.unit1 _)))
      (M.le_trans (M.tens_mono (M.bang_unit c) (M.le_trans (M.tens_mono (M.bang_le a) (M.le_refl _))
          (M.le_trans (M.tens_comm _ _) (M.unit1 _)))) (M.unit1 _))
  exact M.le_trans (M.tens_mono (M.le_refl _) (M.le_trans (M.unit2 _) (M.tens_comm _ _)))
    (hP [c, a] _ k)

include hP in
theorem seely2 (c a : M.car) : M.le (M.bang (M.wth c a)) (M.tens (M.bang c) (M.bang a)) :=
  M.le_trans (M.bang_dup _)
    (M.tens_mono (bang_mono M hP (M.le_trans (M.bang_le _) (M.wth_l _ _)))
                 (bang_mono M hP (M.le_trans (M.bang_le _) (M.wth_r _ _))))

include hP in
/-- the co-Kleisli Heyting algebra: a ≤! b ⟺ !a ≤ b -/
def coKleisli : HA.{u} where
  car := M.car
  le a b := M.le (M.bang a) b
  le_refl a := M.bang_le a
  le_trans h k := M.le_trans (bang_mono M hP h) k
  top := M.one
  bot := M.zero
  meet := M.wth
  join a b := M.pls (M.bang a) (M.bang b)
  imp a b := M.lolli (M.bang a) b
  le_top a := M.bang_unit a
  bot_le a := M.le_trans (M.bang_le _) (M.zero_le a)
  meet_l a b := M.le_trans (M.bang_le _) (M.wth_l a b)
  meet_r a b := M.le_trans (M.bang_le _) (M.wth_r a b)
  meet_univ h k := M.wth_univ h k
  join_l _ _ := M.pls_l _ _
  join_r _ _ := M.pls_r _ _
  join_univ h k := M.le_trans (M.bang_le _) (M.pls_univ h k)
  imp_adj := ⟨fun h => M.adj.mp (M.le_trans (M.tens_comm _ _) (M.le_trans (seely1 M hP _ _) h)),
              fun h => M.le_trans (seely2 M hP _ _) (M.le_trans (M.tens_comm _ _) (M.adj.mpr h))⟩

theorem cong2 {α β γ : Sort _} (f : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a') (h2 : b = b') :
    f a b = f a' b' := by
  cases h1
  cases h2
  rfl

/-- the Girard translation into linear formulas -/
def girard : Prp.Form → LForm
  | .var n => .var n
  | .bot => .zero
  | .and a b => .wth (girard a) (girard b)
  | .or a b => .pls (.bang (girard a)) (.bang (girard b))
  | .imp a b => .lolli (.bang (girard a)) (girard b)

theorem girard_interp (v : Nat → M.car) : (φ : Prp.Form) →
    Prp.interp (coKleisli M hP) v M.zero φ = interp M v (girard φ)
  | .var _ => rfl
  | .bot => rfl
  | .and a b => cong2 M.wth (girard_interp v a) (girard_interp v b)
  | .or a b => cong2 (fun x y => M.pls (M.bang x) (M.bang y)) (girard_interp v a) (girard_interp v b)
  | .imp a b => cong2 (fun x y => M.lolli (M.bang x) y) (girard_interp v a) (girard_interp v b)

include hP in
/-- every intuitionistic theorem is valid under the Girard translation: !1 ≤ ⟦φ*⟧ -/
theorem girard_valid {φ : Prp.Form} (d : Prp.PD true (fun _ => False) φ) (v : Nat → M.car) :
    M.le (M.bang M.one) (interp M v (girard φ)) :=
  girard_interp M hP v φ ▸
    Prp.valid (coKleisli M hP) d v M.zero (fun _ x => M.le_trans (M.bang_le _) (M.zero_le x))

end Girard

/-! ## Łukasiewicz three-valued model: contraction fails -/

inductive L3 where
  | z : L3
  | h : L3
  | o : L3

namespace L3

def rk : L3 → Nat
  | z => 0
  | h => 1
  | o => 2

def le (a b : L3) : Prop := Nat.ble (rk a) (rk b) = true

def tens : L3 → L3 → L3
  | z, z => z
  | z, h => z
  | z, o => z
  | h, z => z
  | h, h => z
  | h, o => h
  | o, z => z
  | o, h => h
  | o, o => o

def lolli : L3 → L3 → L3
  | z, z => o
  | z, h => o
  | z, o => o
  | h, z => h
  | h, h => o
  | h, o => o
  | o, z => z
  | o, h => h
  | o, o => o

def wth : L3 → L3 → L3
  | z, z => z
  | z, h => z
  | z, o => z
  | h, z => z
  | h, h => h
  | h, o => h
  | o, z => z
  | o, h => h
  | o, o => o

def pls : L3 → L3 → L3
  | z, z => z
  | z, h => h
  | z, o => o
  | h, z => h
  | h, h => h
  | h, o => o
  | o, z => o
  | o, h => o
  | o, o => o

def bang : L3 → L3
  | z => z
  | h => z
  | o => o

def M3 : CRL where
  car := L3
  le := le
  le_refl a := by cases a <;> rfl
  le_trans {a b c} := by cases a <;> cases b <;> cases c <;> intro p q <;> first | rfl | exact p | exact q
  one := o
  tens := tens
  lolli := lolli
  wth := wth
  pls := pls
  zero := z
  bang := bang
  tens_mono {a a' b b'} := by
    cases a <;> cases a' <;> cases b <;> cases b' <;> intro p q <;> first | rfl | exact p | exact q
  tens_comm a b := by cases a <;> cases b <;> rfl
  assoc1 a b c := by cases a <;> cases b <;> cases c <;> rfl
  assoc2 a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit1 a := by cases a <;> rfl
  unit2 a := by cases a <;> rfl
  adj {a b c} := by
    cases a <;> cases b <;> cases c <;> exact ⟨fun p => p, fun p => p⟩
  wth_l a b := by cases a <;> cases b <;> rfl
  wth_r a b := by cases a <;> cases b <;> rfl
  wth_univ {a b c} := by cases a <;> cases b <;> cases c <;> intro p q <;> first | rfl | exact p | exact q
  pls_l a b := by cases a <;> cases b <;> rfl
  pls_r a b := by cases a <;> cases b <;> rfl
  pls_univ {a b c} := by cases a <;> cases b <;> cases c <;> intro p q <;> first | rfl | exact p | exact q
  zero_le a := by cases a <;> rfl
  bang_le a := by cases a <;> rfl
  bang_unit a := by cases a <;> rfl
  bang_dup a := by cases a <;> rfl

theorem tens_z (c : L3) : tens z c = z := by cases c <;> rfl

theorem tens_o (c : L3) : tens o c = c := by cases c <;> rfl

/-- a product of banged elements is `o` or `z` -/
theorem ctx_bang : (l : List L3) → M3.ctx (l.map bang) = o ∨ M3.ctx (l.map bang) = z
  | [] => Or.inl rfl
  | z :: _ => Or.inr (tens_z _)
  | h :: _ => Or.inr (tens_z _)
  | o :: l => match ctx_bang l with
    | Or.inl e => Or.inl ((tens_o _).trans e)
    | Or.inr e => Or.inr ((tens_o _).trans e)

theorem key : (c a : L3) → (c = o ∨ c = z) → le c a → le c (bang a)
  | o, o, _, _ => rfl
  | o, h, _, k => k
  | o, z, _, k => k
  | z, _, _, _ => rfl
  | h, _, e, _ => (e.elim (fun q => L3.noConfusion q) (fun q => L3.noConfusion q))

theorem prom : M3.PromOK := fun l a k => key _ a (ctx_bang l) k

end L3

/-- contraction p ⊸ p ⊗ p is not derivable -/
theorem no_contraction : ¬ LD [] (.lolli (.var 0) (.tens (.var 0) (.var 0))) :=
  fun d => Bool.noConfusion (soundness L3.M3 (fun _ => L3.h) L3.prom d)

end Lin

end Found

#print axioms Found.Lin.CRL.ev
#print axioms Found.Lin.CRL.swap
#print axioms Found.Lin.CRL.ctx_append
#print axioms Found.Lin.perm_le
#print axioms Found.Lin.cI_append
#print axioms Found.Lin.soundness
#print axioms Found.Lin.tens_le_wth
#print axioms Found.Lin.wth_le_tens
#print axioms Found.Lin.toHA
#print axioms Found.Lin.ofHA
#print axioms Found.Lin.ofHA_prom
#print axioms Found.Lin.bang_mono
#print axioms Found.Lin.seely1
#print axioms Found.Lin.seely2
#print axioms Found.Lin.coKleisli
#print axioms Found.Lin.girard_interp
#print axioms Found.Lin.girard_valid
#print axioms Found.Lin.L3.M3
#print axioms Found.Lin.L3.prom
#print axioms Found.Lin.no_contraction
#print axioms Found.Lin.perm_ge
#print axioms Found.Lin.cI_map_bang
#print axioms Found.Lin.cong2
#print axioms Found.Lin.L3.tens_z
#print axioms Found.Lin.L3.tens_o
#print axioms Found.Lin.L3.ctx_bang
#print axioms Found.Lin.L3.key
