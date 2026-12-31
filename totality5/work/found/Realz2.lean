/-
  T178, realization, part 2. found/Realz2 — Artemov's logic of proofs LP:
  * proof polynomials (variables, constants, application ·, sum +, proof
    checker !) and formulas with t : A;
  * the Hilbert system with hypotheses: classical propositional axioms,
    t:(A→B) → s:A → (t·s):B, t:A → (t+s):A, s:A → (t+s):A, t:A → A,
    t:A → !t:(t:A), and axiom necessitation c : A for every constant c and
    axiom A (total constant specification);
  * weakening, the deduction theorem, double negation;
  * substitution of a proof polynomial for the variable u keeps derivations;
  * lifting: from hypotheses x:C₁, …, x:Cₙ ⊢ B there is a u-free
    polynomial t with x:C₁, …, x:Cₙ ⊢ t:B;
  * summands: t:A → s:A whenever t is a summand of s.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Realz1

namespace Found

namespace RZ

inductive JT where
  | var : Nat → JT
  | cst : Nat → JT
  | app : JT → JT → JT
  | sum : JT → JT → JT
  | bang : JT → JT

inductive JF where
  | atom : Nat → JF
  | bot : JF
  | imp : JF → JF → JF
  | pf : JT → JF → JF

def jneg (a : JF) : JF := .imp a .bot

/-- the axioms of LP -/
inductive LAx : JF → Prop where
  | k (a b : JF) : LAx (.imp a (.imp b a))
  | s (a b c : JF) : LAx (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | dne (a : JF) : LAx (.imp (jneg (jneg a)) a)
  | app (t s : JT) (a b : JF) : LAx (.imp (.pf t (.imp a b)) (.imp (.pf s a) (.pf (.app t s) b)))
  | sumL (t s : JT) (a : JF) : LAx (.imp (.pf t a) (.pf (.sum t s) a))
  | sumR (t s : JT) (a : JF) : LAx (.imp (.pf s a) (.pf (.sum t s) a))
  | refl (t : JT) (a : JF) : LAx (.imp (.pf t a) a)
  | chk (t : JT) (a : JF) : LAx (.imp (.pf t a) (.pf (.bang t) (.pf t a)))

/-- derivability from hypotheses -/
inductive Der (H : List JF) : JF → Prop where
  | hyp {a : JF} : a ∈ H → Der H a
  | ax {a : JF} : LAx a → Der H a
  | cn (c : Nat) {a : JF} : LAx a → Der H (.pf (.cst c) a)
  | mp {a b : JF} : Der H (.imp a b) → Der H a → Der H b

def JSub (A B : List JF) : Prop := ∀ x, x ∈ A → x ∈ B

theorem jsub_cons (x : JF) {A B : List JF} (h : JSub A B) : JSub (x :: A) (x :: B) := fun _ m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (h _ m')

theorem der_weak {H : List JF} {a : JF} (d : Der H a) {H' : List JF} (s : JSub H H') : Der H' a := by
  induction d with
  | hyp m => exact .hyp (s _ m)
  | ax h => exact .ax h
  | cn c h => exact .cn c h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem der_id (H : List JF) (a : JF) : Der H (.imp a a) :=
  .mp (.mp (.ax (.s a (.imp a a) a)) (.ax (.k a (.imp a a)))) (.ax (.k a a))

/-- the deduction theorem -/
theorem deduction {H : List JF} {a b : JF} (d : Der (a :: H) b) : Der H (.imp a b) := by
  induction d with
  | hyp m =>
    cases m with
    | head => exact der_id H _
    | tail _ m' => exact .mp (.ax (.k _ a)) (.hyp m')
  | ax h => exact .mp (.ax (.k _ a)) (.ax h)
  | cn c h => exact .mp (.ax (.k _ a)) (.cn c h)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.ax (.s _ _ _)) ih1) ih2

/-- from H, ¬a ⊢ ⊥ infer H ⊢ a -/
theorem by_contra {H : List JF} {a : JF} (d : Der (jneg a :: H) .bot) : Der H a :=
  .mp (.ax (.dne a)) (deduction d)

/-! ## substitution for the variable u = var 1 -/

def tsub (s : JT) : JT → JT
  | .var 1 => s
  | .var 0 => .var 0
  | .var (n + 2) => .var (n + 2)
  | .cst c => .cst c
  | .app a b => .app (tsub s a) (tsub s b)
  | .sum a b => .sum (tsub s a) (tsub s b)
  | .bang a => .bang (tsub s a)

def fsub (s : JT) : JF → JF
  | .atom n => .atom n
  | .bot => .bot
  | .imp a b => .imp (fsub s a) (fsub s b)
  | .pf t a => .pf (tsub s t) (fsub s a)

def mapF (s : JT) : List JF → List JF
  | [] => []
  | a :: l => fsub s a :: mapF s l

theorem mem_mapF (s : JT) {a : JF} : {H : List JF} → a ∈ H → fsub s a ∈ mapF s H
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ m => .tail _ (mem_mapF s m)

theorem lax_sub (s : JT) {a : JF} (h : LAx a) : LAx (fsub s a) := by
  cases h with
  | k => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | app => exact .app _ _ _ _
  | sumL => exact .sumL _ _ _
  | sumR => exact .sumR _ _ _
  | refl => exact .refl _ _
  | chk => exact .chk _ _

theorem der_sub (s : JT) {H : List JF} {a : JF} (d : Der H a) : Der (mapF s H) (fsub s a) := by
  induction d with
  | hyp m => exact .hyp (mem_mapF s m)
  | ax h => exact .ax (lax_sub s h)
  | cn c h => exact .cn c (lax_sub s h)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- composition of substitutions -/
theorem tsub_tsub (a b : JT) : (c : JT) → tsub a (tsub b c) = tsub (tsub a b) c
  | .var 1 => rfl
  | .var 0 => rfl
  | .var (_ + 2) => rfl
  | .cst _ => rfl
  | .app c d => by show JT.app _ _ = JT.app _ _; rw [tsub_tsub a b c, tsub_tsub a b d]
  | .sum c d => by show JT.sum _ _ = JT.sum _ _; rw [tsub_tsub a b c, tsub_tsub a b d]
  | .bang c => by show JT.bang _ = JT.bang _; rw [tsub_tsub a b c]

/-- terms without u -/
def UFree : JT → Prop
  | .var 1 => False
  | .var 0 => True
  | .var (_ + 2) => True
  | .cst _ => True
  | .app a b => UFree a ∧ UFree b
  | .sum a b => UFree a ∧ UFree b
  | .bang a => UFree a

theorem tsub_ufree (s : JT) : (t : JT) → UFree t → tsub s t = t
  | .var 1, h => h.elim
  | .var 0, _ => rfl
  | .var (_ + 2), _ => rfl
  | .cst _, _ => rfl
  | .app a b, h => by show JT.app _ _ = _; rw [tsub_ufree s a h.1, tsub_ufree s b h.2]
  | .sum a b, h => by show JT.sum _ _ = _; rw [tsub_ufree s a h.1, tsub_ufree s b h.2]
  | .bang a, h => by show JT.bang _ = _; rw [tsub_ufree s a h]

/-! ## lifting -/

/-- the hypotheses are justified by the variable x = var 0 -/
def XHyp (H : List JF) : Prop := ∀ h, h ∈ H → ∃ c, h = .pf (.var 0) c

theorem lifting {H : List JF} (hx : XHyp H) {b : JF} (d : Der H b) : ∃ t, UFree t ∧ Der H (.pf t b) := by
  induction d with
  | hyp m => exact match hx _ m with
    | ⟨c, e⟩ => ⟨.bang (.var 0), trivial, by rw [e]; exact .mp (.ax (.chk _ _)) (.hyp (e ▸ m))⟩
  | ax h => exact ⟨.cst 0, trivial, .cn 0 h⟩
  | cn c h => exact ⟨.bang (.cst c), trivial, .mp (.ax (.chk _ _)) (.cn c h)⟩
  | mp _ _ ih1 ih2 => exact match ih1, ih2 with
    | ⟨t1, u1, d1⟩, ⟨t2, u2, d2⟩ => ⟨.app t1 t2, ⟨u1, u2⟩, .mp (.mp (.ax (.app _ _ _ _)) d1) d2⟩

/-! ## summands -/

inductive Smd (t : JT) : JT → Prop where
  | self : Smd t t
  | l {a : JT} (b : JT) : Smd t a → Smd t (.sum a b)
  | r (a : JT) {b : JT} : Smd t b → Smd t (.sum a b)

theorem smd_trans {t a b : JT} (h1 : Smd t a) (h2 : Smd a b) : Smd t b := by
  induction h2 with
  | self => exact h1
  | l c _ ih => exact .l c ih
  | r c _ ih => exact .r c ih

theorem smd_sub (s : JT) {t a : JT} (h : Smd t a) : Smd (tsub s t) (tsub s a) := by
  induction h with
  | self => exact .self
  | l b _ ih => exact .l _ ih
  | r a _ ih => exact .r _ ih

theorem smd_der {t a : JT} (h : Smd t a) (H : List JF) (c : JF) : Der H (.imp (.pf t c) (.pf a c)) := by
  induction h with
  | self => exact der_id H _
  | l b _ ih => exact .mp (.mp (.ax (.s _ _ _)) (.mp (.ax (.k _ _)) (.ax (.sumL _ b c)))) ih
  | r a _ ih => exact .mp (.mp (.ax (.s _ _ _)) (.mp (.ax (.k _ _)) (.ax (.sumR a _ c)))) ih

end RZ

end Found

#print axioms Found.RZ.der_weak
#print axioms Found.RZ.deduction
#print axioms Found.RZ.by_contra
#print axioms Found.RZ.der_sub
#print axioms Found.RZ.tsub_tsub
#print axioms Found.RZ.tsub_ufree
#print axioms Found.RZ.lifting
#print axioms Found.RZ.smd_trans
#print axioms Found.RZ.smd_sub
#print axioms Found.RZ.smd_der
#print axioms Found.RZ.jsub_cons
#print axioms Found.RZ.der_id
#print axioms Found.RZ.mem_mapF
#print axioms Found.RZ.lax_sub
