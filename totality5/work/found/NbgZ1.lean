/-
  T91, NBG over ZF, part 1. found/NbgZ1 — the class model over a model of
  ZF (Leibniz extensionality), for the semantic proof of conservativity:
  * L0: formulas whose only atoms are membership atoms ∈ (symbol 0, two
    arguments);
  * in a structure D with Leibniz extensionality (coextensive sets are
    members of the same sets), every L0 formula is invariant under replacing
    variables by coextensive ones;
  * the class structure D' = D ⊕ (definable classes: an L0 formula with
    parameters); the extension of an element, coextension, membership
    (A ∈ B iff A is coextensive with a set lying in the extension of B) and
    the set predicate M (coextensive with a set) — all invariant under
    coextension.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.FOClassicalT

namespace Found

namespace NBGc

open FO FOCT

/-- the language of ZF: membership atoms only -/
def L0 : Fm → Prop
  | .atom r l => r = 0 ∧ ∃ a b, l = [a, b]
  | .bot => True
  | .conj a b => L0 a ∧ L0 b
  | .disj a b => L0 a ∧ L0 b
  | .imp a b => L0 a ∧ L0 b
  | .all a => L0 a
  | .ex a => L0 a

theorem l0_ren (ρ : Nat → Nat) : (φ : Fm) → L0 φ → L0 (ren ρ φ)
  | .atom _ _, h => match h with
    | ⟨e0, a, b, e⟩ => ⟨e0, ρ a, ρ b, by rw [e]; rfl⟩
  | .bot, _ => trivial
  | .conj a b, h => ⟨l0_ren ρ a h.1, l0_ren ρ b h.2⟩
  | .disj a b, h => ⟨l0_ren ρ a h.1, l0_ren ρ b h.2⟩
  | .imp a b, h => ⟨l0_ren ρ a h.1, l0_ren ρ b h.2⟩
  | .all a, h => l0_ren (up ρ) a h
  | .ex a, h => l0_ren (up ρ) a h

section D

variable {D : Type} (R : Nat → List D → Prop)

def mem (x y : D) : Prop := R 0 [x, y]

/-- coextension -/
def Ceq (x y : D) : Prop := ∀ u, mem R u x ↔ mem R u y

/-- Leibniz extensionality: coextensive sets lie in the same sets -/
def ExtD : Prop := ∀ x y z, Ceq R x y → mem R x z → mem R y z

theorem ceq_refl (x : D) : Ceq R x x := fun _ => Iff.rfl
theorem ceq_symm {x y : D} (h : Ceq R x y) : Ceq R y x := fun u => (h u).symm

theorem mem_resp (hE : ExtD R) {x x' y y' : D} (hx : Ceq R x x') (hy : Ceq R y y') (h : mem R x y) : mem R x' y' :=
  (hy x').1 (hE x x' y hx h)

theorem ext_ceq {v w : Nat → D} (h : ∀ n, Ceq R (v n) (w n)) (d : D) : ∀ n, Ceq R (ext v d n) (ext w d n)
  | 0 => ceq_refl R d
  | n + 1 => h n

/-- L0 formulas are invariant under coextension -/
theorem sat_ceq (hE : ExtD R) : (φ : Fm) → L0 φ → {v w : Nat → D} → (∀ n, Ceq R (v n) (w n)) →
    Sat R φ v → Sat R φ w
  | .atom _ _, hl, v, w, h, s => match hl with
    | ⟨e0, a, b, e⟩ => by
      subst e0; subst e
      exact mem_resp R hE (h a) (h b) s
  | .bot, _, _, _, _, s => s
  | .conj a b, hl, _, _, h, s => ⟨sat_ceq hE a hl.1 h s.1, sat_ceq hE b hl.2 h s.2⟩
  | .disj a b, hl, _, _, h, s => s.elim (fun x => Or.inl (sat_ceq hE a hl.1 h x))
      (fun y => Or.inr (sat_ceq hE b hl.2 h y))
  | .imp a b, hl, _, _, h, s => fun x =>
      sat_ceq hE b hl.2 h (s (sat_ceq hE a hl.1 (fun n => ceq_symm R (h n)) x))
  | .all a, hl, _, _, h, s => fun d => sat_ceq hE a hl (ext_ceq R h d) (s d)
  | .ex a, hl, _, _, h, s => match s with
    | ⟨d, x⟩ => ⟨d, sat_ceq hE a hl (ext_ceq R h d) x⟩

theorem sat_ceq_iff (hE : ExtD R) (φ : Fm) (hl : L0 φ) {v w : Nat → D} (h : ∀ n, Ceq R (v n) (w n)) :
    Sat R φ v ↔ Sat R φ w :=
  ⟨sat_ceq R hE φ hl h, sat_ceq R hE φ hl (fun n => ceq_symm R (h n))⟩

/-! ## the class structure -/

/-- a definable class: an L0 formula (variable 0 = the member) with parameters -/
abbrev Cl (D : Type) : Type := {χ : Fm // L0 χ} × (Nat → D)

abbrev D' (D : Type) : Type := D ⊕ Cl D

/-- the extension of an element of D' -/
def ext' : D' D → D → Prop
  | .inl x => fun u => mem R u x
  | .inr c => fun u => Sat R c.1.1 (ext c.2 u)

def Ceq' (A B : D' D) : Prop := ∀ u, ext' R A u ↔ ext' R B u

def memb (A B : D' D) : Prop := ∃ x, Ceq' R A (.inl x) ∧ ext' R B x

def IsM (A : D' D) : Prop := ∃ x, Ceq' R A (.inl x)

/-- the relations of the class structure: 0 = membership, 1 = being a set -/
def R' : Nat → List (D' D) → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [a, b] => memb R a b
  | 0, _ :: _ :: _ :: _ => False
  | 1, [] => False
  | 1, [a] => IsM R a
  | 1, _ :: _ :: _ => False
  | _ + 2, _ => False

theorem ceq'_refl (A : D' D) : Ceq' R A A := fun _ => Iff.rfl
theorem ceq'_symm {A B : D' D} (h : Ceq' R A B) : Ceq' R B A := fun u => (h u).symm
theorem ceq'_trans {A B C : D' D} (h1 : Ceq' R A B) (h2 : Ceq' R B C) : Ceq' R A C :=
  fun u => (h1 u).trans (h2 u)

theorem ext_ceq0 (p : Nat → D) {u u' : D} (h : Ceq R u u') : ∀ n, Ceq R (ext p u n) (ext p u' n)
  | 0 => h
  | _ + 1 => ceq_refl R _

/-- extensions respect coextension of the argument -/
theorem ext'_resp (hE : ExtD R) : (A : D' D) → {u u' : D} → Ceq R u u' → ext' R A u → ext' R A u'
  | .inl _, _, _, h, s => hE _ _ _ h s
  | .inr c, _, _, h, s => sat_ceq R hE c.1.1 c.1.2 (ext_ceq0 R c.2 h) s

theorem ceq'_inl {x y : D} : Ceq' R (.inl x) (.inl y) ↔ Ceq R x y := Iff.rfl

theorem memb_resp {A A' B B' : D' D} (ha : Ceq' R A A') (hb : Ceq' R B B') (h : memb R A B) : memb R A' B' :=
  match h with
  | ⟨x, hx, hm⟩ => ⟨x, ceq'_trans R (ceq'_symm R ha) hx, (hb x).1 hm⟩

theorem isM_resp {A A' : D' D} (ha : Ceq' R A A') (h : IsM R A) : IsM R A' :=
  match h with
  | ⟨x, hx⟩ => ⟨x, ceq'_trans R (ceq'_symm R ha) hx⟩

/-- on sets, membership of D' is membership of D -/
theorem memb_inl (hE : ExtD R) (x y : D) : memb R (.inl x) (.inl y) ↔ mem R x y :=
  ⟨fun ⟨x', hx, hm⟩ => hE x' x y (ceq_symm R hx) hm, fun h => ⟨x, ceq'_refl R _, h⟩⟩

theorem isM_inl (x : D) : IsM R (.inl x) := ⟨x, ceq'_refl R _⟩

/-- members of anything are sets -/
theorem memb_isM {A B : D' D} (h : memb R A B) : IsM R A :=
  match h with
  | ⟨x, hx, _⟩ => ⟨x, hx⟩

/-- for a set u, membership in B is lying in the extension of B -/
theorem memb_inl_l (hE : ExtD R) (u : D) (B : D' D) : memb R (.inl u) B ↔ ext' R B u :=
  ⟨fun ⟨_, hx, hm⟩ => ext'_resp R hE B (ceq_symm R hx) hm, fun h => ⟨u, ceq'_refl R _, h⟩⟩

/-- every set is coextensive with a class -/
def asCl (x : D) : Cl D := (⟨.atom 0 [0, 1], ⟨rfl, 0, 1, rfl⟩⟩, fun _ => x)

theorem asCl_ceq (x : D) : Ceq' R (.inl x) (.inr (asCl x)) := fun _ => Iff.rfl

end D

end NBGc

end Found

#print axioms Found.NBGc.l0_ren
#print axioms Found.NBGc.mem_resp
#print axioms Found.NBGc.sat_ceq
#print axioms Found.NBGc.sat_ceq_iff
#print axioms Found.NBGc.R'
#print axioms Found.NBGc.ceq'_trans
#print axioms Found.NBGc.ext'_resp
#print axioms Found.NBGc.memb_resp
#print axioms Found.NBGc.isM_resp
#print axioms Found.NBGc.memb_inl
#print axioms Found.NBGc.memb_isM
#print axioms Found.NBGc.memb_inl_l
#print axioms Found.NBGc.asCl_ceq
#print axioms Found.NBGc.ceq_refl
#print axioms Found.NBGc.ceq_symm
#print axioms Found.NBGc.ext_ceq
#print axioms Found.NBGc.ceq'_refl
#print axioms Found.NBGc.ceq'_symm
#print axioms Found.NBGc.ext_ceq0
#print axioms Found.NBGc.ceq'_inl
#print axioms Found.NBGc.isM_inl
