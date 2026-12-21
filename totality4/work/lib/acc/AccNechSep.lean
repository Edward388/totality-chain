/-
  lib/acc/AccNechSep.lean — T46 shared library, P vs NP cell 5' (combination C2 of work/PNP_MAG.md): how a function
  with many subfunctions on a block forces many Nechiporuk descriptions (AccNechAF). If an ACC0 formula g computes F,
  two outside assignments with different subfunctions have different descriptions, and a non-constant subfunction
  forces g to depend on the block.
    dep_of_nonconst   F (mix y z) ≠ F (mix y' z) ⇒ dA g = true
    sub_ne_D          F (mix y z1) ≠ F (mix y z2) ⇒ D z1 g ≠ D z2 g
    pair_ne_D         pairwise different subfunctions on a list of outside assignments ⇒ pairwise different descriptions
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechAF
import lib.acc.AccMcsp

namespace LibAccNechSep
open Found.Pnp815 LibAccNechAF

theorem dep_of_nonconst (inB : Nat → Bool) (g : AF) (F : (Nat → Bool) → Bool) (hg : ∀ x, evA x g = F x)
    (y y' z : Nat → Bool) (hne : F (mix inB y z) ≠ F (mix inB y' z)) : dA inB g = true := by
  cases hd : dA inB g with
  | true => rfl
  | false =>
    exact absurd (((hg _).symm.trans (ev_free inB y z g hd)).trans ((ev_free inB y' z g hd).symm.trans (hg _))) hne

theorem sub_ne_D (inB : Nat → Bool) (g : AF) (F : (Nat → Bool) → Bool) (hg : ∀ x, evA x g = F x)
    (y z1 z2 : Nat → Bool) (hd : dA inB g = true) (hne : F (mix inB y z1) ≠ F (mix inB y z2)) :
    D inB z1 g ≠ D inB z2 g := fun he =>
  hne ((hg _).symm.trans ((nech_af inB y z1 z2 g hd he).trans (hg _)))

/-- pairwise property on a list. -/
def PW {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | a :: l => (∀ b, LibAccMcsp.Mem b l → R a b) ∧ PW R l

theorem pw_map {α β : Type} (R : α → α → Prop) (S : β → β → Prop) (f : α → β) (h : ∀ a b, R a b → S (f a) (f b)) :
    ∀ l : List α, PW R l → PW S (LibAccMcsp.mapB f l)
  | [], _ => trivial
  | a :: l, hp => ⟨fun b hb => by
      match LibAccMcsp.mem_map_inv f b l hb with
      | ⟨c, hc, he⟩ => rw [he]; exact h a c (hp.1 c hc), pw_map R S f h l hp.2⟩

/-- **Pairwise different subfunctions give pairwise different descriptions.** -/
theorem pair_ne_D (inB : Nat → Bool) (g : AF) (F : (Nat → Bool) → Bool) (hg : ∀ x, evA x g = F x)
    (hd : dA inB g = true) (Zs : List (Nat → Bool))
    (hp : PW (fun z1 z2 => ∃ y, F (mix inB y z1) ≠ F (mix inB y z2)) Zs) :
    PW (fun d1 d2 => d1 ≠ d2) (LibAccMcsp.mapB (fun z => D inB z g) Zs) :=
  pw_map _ _ _ (fun z1 z2 h => match h with | ⟨y, hy⟩ => sub_ne_D inB g F hg y z1 z2 hd hy) Zs hp

end LibAccNechSep

#print axioms LibAccNechSep.dep_of_nonconst
#print axioms LibAccNechSep.sub_ne_D
#print axioms LibAccNechSep.pw_map
#print axioms LibAccNechSep.pair_ne_D
