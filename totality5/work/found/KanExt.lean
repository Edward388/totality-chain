/-
  T149. found/KanExt — Kan extensions as a point, in the order-enriched
  case of the category parameter: for monotone f : P → Q and g : P → L into
  a frame L (T115, complete), the left Kan extension
      (Lan_f g)(q) = ⋁ { g p | f p ≤ q }
  satisfies the universal property  Lan_f g ≤ h  ⟺  g ≤ h ∘ f  (h monotone),
  and is itself monotone. The right Kan extension is dual (meets).
  (Set-valued Kan extensions as coends are the line to T95/T59 localization.)

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Locale

namespace Found

namespace Kan

universe u

variable (L : Loc.Frame.{u}) {P Q : Type u} (leP : P → P → Prop) (leQ : Q → Q → Prop)
  (transQ : ∀ {a b c}, leQ a b → leQ b c → leQ a c) (reflQ : ∀ a, leQ a a)

def lan (f : P → Q) (g : P → L.car) (q : Q) : L.car :=
  L.sup (fun x : {p : P // leQ (f p) q} => g x.val)

include transQ in
theorem lan_mono (f : P → Q) (g : P → L.car) {q q' : Q} (h : leQ q q') :
    L.le (lan L leQ f g q) (lan L leQ f g q') :=
  L.sup_least _ _ (fun x => L.sup_ub (fun x : {p : P // leQ (f p) q'} => g x.val) ⟨x.val, transQ x.property h⟩)

include reflQ in
/-- the universal property of the left Kan extension -/
theorem lan_universal (f : P → Q) (g : P → L.car) (h : Q → L.car)
    (hm : ∀ {q q'}, leQ q q' → L.le (h q) (h q')) :
    (∀ q, L.le (lan L leQ f g q) (h q)) ↔ (∀ p, L.le (g p) (h (f p))) :=
  ⟨fun k p => L.le_trans (L.sup_ub (fun x : {p' : P // leQ (f p') (f p)} => g x.val) ⟨p, reflQ (f p)⟩) (k (f p)),
   fun k _ => L.sup_least _ _ (fun x => L.le_trans (k x.val) (hm x.property))⟩

end Kan

end Found

#print axioms Found.Kan.lan_mono
#print axioms Found.Kan.lan_universal
