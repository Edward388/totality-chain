/-
  T148. found/Beth — Beth semantics as a point: on the binary tree of finite
  bit strings (T108's conditions), "U holds on a bar above w" (every infinite
  path through w eventually enters U) is a nucleus on upsets; Beth truth
  values are its fixed points (T108 fixHA), a Heyting algebra — so
  intuitionistic logic is sound for Beth models (T65), and Beth = sheaves for
  the bar topology (T95 line).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Forcing

namespace Found

namespace Beth

open Forcing

def shift (α : Nat → Bool) : Nat → Bool := fun k => α (k + 1)

def pfx : (Nat → Bool) → Nat → List Bool
  | _, 0 => []
  | α, n + 1 => α 0 :: pfx (shift α) n

theorem pre_pfx : (w : List Bool) → ∀ (α : Nat → Bool) (n : Nat), Pre w (pfx α n) → ∃ n', pfx α n' = w
  | [], _, _, _ => ⟨0, rfl⟩
  | b :: w, α, n, h => by
    cases n with
    | zero => cases h
    | succ n =>
      cases h with
      | cons _ h' =>
        match pre_pfx w (shift α) n h' with
        | ⟨n', e⟩ => exact ⟨n' + 1, congrArg (List.cons (α 0)) e⟩

theorem pfx_mono : (m k : Nat) → ∀ α, Pre (pfx α m) (pfx α (m + k))
  | 0, _, _ => .nil _
  | m + 1, k, α => by
    rw [Nat.add_right_comm]
    exact .cons (α 0) (pfx_mono m k (shift α))

def bar (U : Modal.Up Pre) (w : List Bool) : Prop :=
  ∀ α : Nat → Bool, (∃ n, pfx α n = w) → ∃ m, U.p (pfx α m)

def barUp (U : Modal.Up Pre) : Modal.Up Pre :=
  ⟨bar U, fun w _ r h α ⟨n, e⟩ =>
    match pre_pfx w α n (e ▸ r) with
    | ⟨n', e'⟩ => h α ⟨n', e'⟩⟩

def barNucleus : Nucleus H2 where
  j := barUp
  infl U w hU α := fun ⟨n, e⟩ => ⟨n, e ▸ hU⟩
  idem U w h α hα := match h α hα with
    | ⟨m, hm⟩ => hm α ⟨m, rfl⟩
  mono {U V} hUV w h α hα := match h α hα with
    | ⟨m, hm⟩ => ⟨m, hUV _ hm⟩
  meet U V w h α hα := match h.1 α hα, h.2 α hα with
    | ⟨m1, h1⟩, ⟨m2, h2⟩ =>
      ⟨m1 + m2, U.up _ _ (pfx_mono m1 m2 α) h1,
        V.up _ _ (by rw [Nat.add_comm]; exact pfx_mono m2 m1 α) h2⟩

/-- Beth truth values: a Heyting algebra -/
def bethHA : HA.{0} := barNucleus.fixHA

/-- soundness of intuitionistic logic in Beth models -/
theorem beth_sound {φ : Prp.Form} (d : Prp.PD true (fun _ => False) φ) (v : Nat → bethHA.car) :
    bethHA.le bethHA.top (Prp.interp bethHA v bethHA.bot φ) :=
  Prp.valid bethHA d v bethHA.bot (fun _ => bethHA.bot_le)

end Beth

end Found

#print axioms Found.Beth.pre_pfx
#print axioms Found.Beth.pfx_mono
#print axioms Found.Beth.barNucleus
#print axioms Found.Beth.bethHA
#print axioms Found.Beth.beth_sound
