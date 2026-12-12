/-
  T89 (Friedman), part 2. found/DNeg2 — set theory without extensionality
  in the language with ∈ only (Friedman 1973; the ε-axioms of Matthews,
  "A Guide to Krivine Realizability for Set Theory", §7): ∈-induction,
  separation, collection (schemes with parameters), pairing ∃c (a ∈ c ∧
  b ∈ c), union ∃b ∀x ∈ a ∀y ∈ x (y ∈ b), weak power set
  ∃b ∀x ∃y ∈ b ∀z (z ∈ y ↔ z ∈ a ∧ z ∈ x), infinity with successors up to
  coextension. With classical logic this is
  ZF∖Ext, with intuitionistic logic IZF∖Ext; the Gödel–Gentzen
  translation commutes with the parameter shifts of the schemes.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DNeg1
import found.NbgZ4

namespace Found

namespace DN

open FO FOCT NBGc

/-- parameters of a scheme: keep the first k variables, shift the rest by j -/
def keep : Nat → Nat → Nat → Nat
  | 0, j, n => n + j
  | _ + 1, _, 0 => 0
  | k + 1, j, n + 1 => keep k j n + 1

def indAx (φ : Fm) : Fm :=
  .imp (.all (.imp (.all (.imp (m 0 1) (ren (keep 1 1) φ))) φ)) (.all φ)

def sepAx (φ : Fm) : Fm :=
  .all (.ex (.all (iffF (m 0 1) (.conj (m 0 2) (ren (keep 1 2) φ)))))

def collAx (φ : Fm) : Fm :=
  .all (.ex (.all (.imp (m 0 2) (.imp (.ex (ren (keep 2 2) φ)) (.ex (.conj (m 0 2) (ren (keep 2 2) φ)))))))

def pairW : Fm := .all (.all (.ex (.conj (m 2 0) (m 1 0))))
def unionW : Fm := .all (.ex (.all (.imp (m 0 2) (.all (.imp (m 0 1) (m 0 2))))))
def wpowAx : Fm := .all (.ex (.all (.ex (.conj (m 0 2) (.all (iffF (m 0 1) (.conj (m 0 4) (m 0 2))))))))
/-- infinity with successors up to coextension: an empty member, and every member x has a member y
  with x ∈ y, x ⊆ y and every member of y in x or coextensive with x -/
def infW : Fm := .ex (.conj (.ex (.conj (m 0 1) (.all (.imp (m 0 1) .bot))))
  (.all (.imp (m 0 1) (.ex (.conj (m 0 2) (.conj (m 1 0) (.conj (.all (.imp (m 0 2) (m 0 1)))
    (.all (.imp (m 0 1) (.disj (m 0 2) (EqF 0 2)))))))))))

/-- ZF without extensionality (classical) / IZF without extensionality (intuitionistic) -/
def ZFE (φ : Fm) : Prop :=
  (∃ θ, L0 θ ∧ φ = indAx θ) ∨ (∃ θ, L0 θ ∧ φ = sepAx θ) ∨ (∃ θ, L0 θ ∧ φ = collAx θ) ∨
  φ = pairW ∨ φ = unionW ∨ φ = wpowAx ∨ φ = infW

/-- intuitionistic derivability from closures of renamed axioms -/
def IPC (T : Fm → Prop) (S : List Fm) (φ : Fm) : Prop :=
  ∃ Δ, (∀ δ, δ ∈ Δ → ∃ j b σ, T b ∧ δ = clo j (ren σ b)) ∧ Pf (Δ ++ S) φ

/-- the translation of a scheme instance is the scheme instance of the translation -/
theorem gg_ren_keep (k j : Nat) (φ : Fm) : gg (ren (keep k j) φ) = ren (keep k j) (gg φ) := (ren_gg φ _).symm

end DN

end Found

#print axioms Found.DN.gg_ren_keep
