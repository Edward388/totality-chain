/-
  T110. found/Nominal — Fraenkel–Mostowski / nominal sets as a point: a set
  with an action of atom permutations (a parameter) in which every element
  has a finite support.
  * Permutations of atoms (functions with a two-sided inverse, compared
    pointwise — no funext).
  * Nominal sets; the atoms are nominal (support {a}); products of nominal
    sets are nominal (support = union).
  The Schanuel topos and FM set theory (atoms + finite support) are the
  known lines (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Compactness

namespace Found

namespace Nom

structure Perm where
  f : Nat → Nat
  g : Nat → Nat
  fg : ∀ a, f (g a) = a
  gf : ∀ a, g (f a) = a

structure NSet where
  X : Type
  act : Perm → X → X
  resp : ∀ π σ, (∀ a, π.f a = σ.f a) → ∀ x, act π x = act σ x

def Fixes (π : Perm) (S : List Nat) : Prop := ∀ a, a ∈ S → π.f a = a

def Supports (N : NSet) (S : List Nat) (x : N.X) : Prop := ∀ π, Fixes π S → N.act π x = x

def Nominal (N : NSet) : Prop := ∀ x, ∃ S, Supports N S x

def atoms : NSet := ⟨Nat, fun π a => π.f a, fun _ _ h a => h a⟩

theorem atoms_nominal : Nominal atoms := fun a => ⟨[a], fun _ h => h a (.head _)⟩

def prod (N M : NSet) : NSet :=
  ⟨N.X × M.X, fun π p => (N.act π p.1, M.act π p.2),
   fun π σ h p => by
     show (N.act π p.1, M.act π p.2) = (N.act σ p.1, M.act σ p.2)
     rw [N.resp π σ h p.1, M.resp π σ h p.2]⟩

theorem prod_nominal (N M : NSet) (hN : Nominal N) (hM : Nominal M) : Nominal (prod N M) :=
  fun p => match hN p.1, hM p.2 with
  | ⟨S, hS⟩, ⟨T, hT⟩ => ⟨S ++ T, fun π h => by
      show (N.act π p.1, M.act π p.2) = p
      rw [hS π (fun a m => h a (Prp.mem_app_l m)), hT π (fun a m => h a (Prp.mem_app_r S m))]
      rfl⟩

end Nom

end Found

#print axioms Found.Nom.atoms_nominal
#print axioms Found.Nom.prod_nominal
