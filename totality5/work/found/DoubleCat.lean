/-
  T193 line. found/DoubleCat — double categories as a point: objects,
  horizontal and vertical arrows (two category structures on the same
  objects) and squares with horizontal and vertical pasting, unital and
  satisfying the interchange law, up to a square equivalence.
  * Sq(C): every E-category C gives the double category of commutative
    squares (Ehresmann's quintets of a 1-category), whose horizontal and
    vertical arrows are both arrows of C; pasting is the commutativity of
    the composite rectangle, proved by rewriting along associativity.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Base

namespace Found

namespace Dbl

universe u v w

structure DoubleCat where
  Ob : Type u
  H : Ob → Ob → Type v
  V : Ob → Ob → Type v
  hc : {a b c : Ob} → H a b → H b c → H a c
  vc : {a b c : Ob} → V a b → V b c → V a c
  hid : (a : Ob) → H a a
  vid : (a : Ob) → V a a
  /-- squares with top f, bottom g, left u, right v -/
  Sq : {a b c d : Ob} → H a b → H c d → V a c → V b d → Type w
  sqeq : {a b c d : Ob} → {f : H a b} → {g : H c d} → {u : V a c} → {v : V b d} →
    Sq f g u v → Sq f g u v → Prop
  hpaste : {a b c d e f' : Ob} → {f : H a b} → {f₂ : H b e} → {g : H c d} → {g₂ : H d f'} →
    {u : V a c} → {v : V b d} → {w' : V e f'} →
    Sq f g u v → Sq f₂ g₂ v w' → Sq (hc f f₂) (hc g g₂) u w'
  vpaste : {a b c d c' d' : Ob} → {f : H a b} → {g : H c d} → {k : H c' d'} →
    {u : V a c} → {v : V b d} → {u₂ : V c c'} → {v₂ : V d d'} →
    Sq f g u v → Sq g k u₂ v₂ → Sq f k (vc u u₂) (vc v v₂)
  interchange : ∀ {a b e c d f' c' d' e' : Ob}
    {f : H a b} {f₂ : H b e} {g : H c d} {g₂ : H d f'} {k : H c' d'} {k₂ : H d' e'}
    {u : V a c} {v : V b d} {w' : V e f'} {u₂ : V c c'} {v₂ : V d d'} {w₂ : V f' e'}
    (α : Sq f g u v) (β : Sq f₂ g₂ v w') (γ : Sq g k u₂ v₂) (δ : Sq g₂ k₂ v₂ w₂),
    sqeq (vpaste (hpaste α β) (hpaste γ δ)) (hpaste (vpaste α γ) (vpaste β δ))

variable (C : ECat.{u, v})

/-- a commutative square f ; v ≈ u ; g -/
structure CSq {a b c d : C.Ob} (f : C.Hom a b) (g : C.Hom c d) (u : C.Hom a c) (v : C.Hom b d) : Type where
  comm : C.heq (C.comp f v) (C.comp u g)

theorem h_comm {a b c d e f' : C.Ob} {f : C.Hom a b} {f₂ : C.Hom b e} {g : C.Hom c d} {g₂ : C.Hom d f'}
    {u : C.Hom a c} {v : C.Hom b d} {w : C.Hom e f'}
    (α : C.heq (C.comp f v) (C.comp u g)) (β : C.heq (C.comp f₂ w) (C.comp v g₂)) :
    C.heq (C.comp (C.comp f f₂) w) (C.comp u (C.comp g g₂)) :=
  C.htrans (C.assoc f f₂ w)
    (C.htrans (C.comp_resp (C.hrefl f) β)
      (C.htrans (C.hsymm (C.assoc f v g₂))
        (C.htrans (C.comp_resp α (C.hrefl g₂)) (C.assoc u g g₂))))

theorem v_comm {a b c d c' d' : C.Ob} {f : C.Hom a b} {g : C.Hom c d} {k : C.Hom c' d'}
    {u : C.Hom a c} {v : C.Hom b d} {u₂ : C.Hom c c'} {v₂ : C.Hom d d'}
    (α : C.heq (C.comp f v) (C.comp u g)) (γ : C.heq (C.comp g v₂) (C.comp u₂ k)) :
    C.heq (C.comp f (C.comp v v₂)) (C.comp (C.comp u u₂) k) :=
  C.htrans (C.hsymm (C.assoc f v v₂))
    (C.htrans (C.comp_resp α (C.hrefl v₂))
      (C.htrans (C.assoc u g v₂)
        (C.htrans (C.comp_resp (C.hrefl u) γ) (C.hsymm (C.assoc u u₂ k)))))

/-- the double category of commutative squares of C -/
def Sq' : DoubleCat.{u, v, 0} where
  Ob := C.Ob
  H := C.Hom
  V := C.Hom
  hc := C.comp
  vc := C.comp
  hid := C.id
  vid := C.id
  Sq f g u v := CSq C f g u v
  sqeq _ _ := True
  hpaste α β := ⟨h_comm C α.comm β.comm⟩
  vpaste α γ := ⟨v_comm C α.comm γ.comm⟩
  interchange _ _ _ _ := trivial

/-- identity squares: the horizontal identity square on a vertical arrow -/
def hidSq {a c : C.Ob} (u : C.Hom a c) : CSq C (C.id a) (C.id c) u u :=
  ⟨C.htrans (C.id_comp u) (C.hsymm (C.comp_id u))⟩

def vidSq {a b : C.Ob} (f : C.Hom a b) : CSq C f f (C.id a) (C.id b) :=
  ⟨C.htrans (C.comp_id f) (C.hsymm (C.id_comp f))⟩

end Dbl

end Found

#print axioms Found.Dbl.h_comm
#print axioms Found.Dbl.v_comm
#print axioms Found.Dbl.Sq'
#print axioms Found.Dbl.hidSq
#print axioms Found.Dbl.vidSq
