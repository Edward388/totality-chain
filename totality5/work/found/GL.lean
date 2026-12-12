/-
  T137. found/GL — provability logic GL as a point on the relation
  coordinate R (T67's semantics reused).

  Löb's axiom □(□p → p) → □p is valid on a frame  ⟺  R is transitive and
  conversely well-founded (every world is accessible for "has a successor
  chain"), both directions constructive:
  * ⇐ by Acc-induction;
  * ⇒ well-foundedness from the valuation p := Acc, transitivity via the
    axiom 4 (derived semantically from Löb) and T67's 4 ⟺ transitive.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: elimination of Acc from Prop (structural).
-/
import found.Modal

namespace Found

namespace Modal

universe u

variable {W : Type u} (R : W → W → Prop)

def Succ (y x : W) : Prop := R x y

def CWF : Prop := ∀ w, Acc (Succ R) w

def LobValid : Prop :=
  ∀ (V : W → Nat → Prop) w,
    sat R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0)))

theorem lob_of_frame (ht : Trans R) (hw : CWF R) : LobValid R := by
  intro V w h
  have key : ∀ v, Acc (Succ R) v → R w v → V v 0 := by
    intro v acc
    induction acc with
    | intro v _ ih =>
      intro r
      exact h v r (fun u r' => ih u r' (ht w v u r r'))
  exact fun v r => key v (hw v) r

theorem cwf_of_lob (hl : LobValid R) : CWF R := by
  intro w
  have hb := hl (fun v _ => Acc (Succ R) v) w
    (fun v _ hv => Acc.intro v (fun u r => hv u r))
  exact Acc.intro w (fun u r => hb u r)

theorem four_of_lob (hl : LobValid R) :
    ∀ (V : W → Nat → Prop) w, sat R V w (.imp (.box (.var 0)) (.box (.box (.var 0)))) := by
  intro V w hp
  -- apply Löb to q := p ∧ □p, encoded as a valuation of variable 0
  have hq := hl (fun v _ => V v 0 ∧ ∀ u, R v u → V u 0) w
    (fun v r hv => ⟨hp v r, fun u r' => (hv u r').1⟩)
  exact fun v r u r' => (hq v r).2 u r'

theorem trans_of_lob (hl : LobValid R) : Trans R :=
  (four_iff_trans R).mp (four_of_lob R hl)

/-- GL frames: Löb ⟺ transitive and conversely well-founded -/
theorem gl_iff : LobValid R ↔ Trans R ∧ CWF R :=
  ⟨fun hl => ⟨trans_of_lob R hl, cwf_of_lob R hl⟩, fun ⟨ht, hw⟩ => lob_of_frame R ht hw⟩

/-- GL is irreflexive on its frames (contrast with T and S4) -/
theorem gl_irrefl (hw : CWF R) (w : W) : ¬ R w w := by
  induction hw w with
  | intro w _ ih => exact fun r => ih w r r

end Modal

end Found

#print axioms Found.Modal.lob_of_frame
#print axioms Found.Modal.cwf_of_lob
#print axioms Found.Modal.four_of_lob
#print axioms Found.Modal.trans_of_lob
#print axioms Found.Modal.gl_iff
#print axioms Found.Modal.gl_irrefl
