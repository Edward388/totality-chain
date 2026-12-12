/-
  T95. found/Sheaf — presheaf toposes and sheaf truth values.

  * For a small E-category C, sieves on c (sets of arrows into c closed
    under precomposition, respecting ≈) form a Heyting algebra.
  * Ω is a setoid-valued presheaf (pullback of sieves), and it classifies
    subpresheaves: for a stable predicate P on a presheaf Q there is a
    natural χ_P : Q → Ω with  P x ⟺ id ∈ χ_P(x),  and any natural map with
    this property agrees with χ_P (uniqueness).  So Psh(C) is a topos in
    the frame, with no size condition on C beyond being an E-category.
  * Grothendieck topologies as nuclei on sieves (T108): the truth values of
    the sheaf subtopos are the fixed sieves, again a Heyting algebra; the
    dense (¬¬) topology is one example.  Sheafification is OPEN (L95a).

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: sieves = Prop-valued predicates (impredicative Prop).
-/
import found.Forcing
import found.Cat

namespace Found

namespace Sh

variable {C : ECat.{0, 0}}

structure Sieve (C : ECat.{0, 0}) (c : C.Ob) where
  S : {d : C.Ob} → C.Hom d c → Prop
  resp : ∀ {d} {f g : C.Hom d c}, C.heq f g → S f → S g
  stable : ∀ {d e} {f : C.Hom d c}, S f → ∀ (g : C.Hom e d), S (C.comp g f)

def SieveHA (C : ECat.{0, 0}) (c : C.Ob) : HA.{0} where
  car := Sieve C c
  le A B := ∀ d (f : C.Hom d c), A.S f → B.S f
  le_refl _ _ _ h := h
  le_trans h k d f x := k d f (h d f x)
  top := ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial⟩
  bot := ⟨fun _ => False, fun _ h => h, fun h _ => h⟩
  meet A B := ⟨fun f => A.S f ∧ B.S f, fun e h => ⟨A.resp e h.1, B.resp e h.2⟩,
    fun h g => ⟨A.stable h.1 g, B.stable h.2 g⟩⟩
  join A B := ⟨fun f => A.S f ∨ B.S f,
    fun e h => h.elim (fun x => Or.inl (A.resp e x)) (fun y => Or.inr (B.resp e y)),
    fun h g => h.elim (fun x => Or.inl (A.stable x g)) (fun y => Or.inr (B.stable y g))⟩
  imp A B := ⟨fun {d} f => ∀ e (g : C.Hom e d), A.S (C.comp g f) → B.S (C.comp g f),
    fun {_} {_ _} e h x g a => B.resp (C.rcong g e) (h x g (A.resp (C.rcong g (C.hsymm e)) a)),
    fun {_ _} {f} h k x g a =>
      B.resp (C.assoc g k f) (h x (C.comp g k) (A.resp (C.hsymm (C.assoc g k f)) a))⟩
  le_top _ _ _ _ := trivial
  bot_le _ _ _ h := h.elim
  meet_l _ _ _ _ h := h.1
  meet_r _ _ _ _ h := h.2
  meet_univ h k d f x := ⟨h d f x, k d f x⟩
  join_l _ _ _ _ h := Or.inl h
  join_r _ _ _ _ h := Or.inr h
  join_univ h k d f x := x.elim (h d f) (k d f)
  imp_adj {A B R} := ⟨fun h _ f r e g a => h e (C.comp g f) ⟨R.stable r g, a⟩,
    fun h d f x => B.resp (C.id_comp f)
      (h d f x.1 d (C.id d) (A.resp (C.hsymm (C.id_comp f)) x.2))⟩

/-- Ω as a setoid-valued presheaf: sieves, acted on by pullback -/
def OmegaP (C : ECat.{0, 0}) : Psh.{0, 0, 0} C where
  obj c := ⟨Sieve C c, fun A B => ∀ d (f : C.Hom d c), A.S f ↔ B.S f,
    fun _ _ _ => Iff.rfl, fun h d f => (h d f).symm, fun h k d f => (h d f).trans (k d f)⟩
  map f A := ⟨fun g => A.S (C.comp g f), fun e h => A.resp (C.lcong e f) h,
    fun h g => A.resp (C.hsymm (C.assoc _ _ _)) (A.stable h g)⟩
  map_eqv f := fun {_ _} h _ g => h _ (C.comp g f)
  map_resp A e _ g := ⟨A.resp (C.rcong g e), A.resp (C.rcong g (C.hsymm e))⟩
  map_id _ A _ g := ⟨A.resp (C.comp_id g), A.resp (C.hsymm (C.comp_id g))⟩
  map_comp f g A _ h := ⟨A.resp (C.hsymm (C.assoc h f g)), A.resp (C.assoc h f g)⟩

/-! ## Ω classifies subpresheaves -/

section Classify
variable (Q : Psh.{0, 0, 0} C)

structure SubP where
  P : {c : C.Ob} → (Q.obj c).car → Prop
  resp : ∀ {c} {x y : (Q.obj c).car}, (Q.obj c).eqv x y → P x → P y
  stable : ∀ {c d} (f : C.Hom d c) {x : (Q.obj c).car}, P x → P (Q.map f x)

variable {Q}

def chi (P : SubP Q) : PNat Q (OmegaP C) where
  app _ x := ⟨fun f => P.P (Q.map f x),
    fun e h => P.resp (Q.map_resp x e) h,
    fun {_ _ f} h g => P.resp ((Q.obj _).symm (Q.map_comp g f x)) (P.stable g h)⟩
  app_eqv _ := fun {_ _} h _ f => ⟨P.resp (Q.map_eqv f h), P.resp (Q.map_eqv f ((Q.obj _).symm h))⟩
  nat f x _ g := ⟨P.resp ((Q.obj _).symm (Q.map_comp g f x)), P.resp (Q.map_comp g f x)⟩

/-- P x ⟺ the identity is in χ_P(x) -/
theorem chi_id (P : SubP Q) {c : C.Ob} (x : (Q.obj c).car) :
    P.P x ↔ ((chi P).app c x).S (C.id c) :=
  ⟨fun h => P.resp ((Q.obj c).symm (Q.map_id c x)) h, fun h => P.resp (Q.map_id c x) h⟩

/-- uniqueness: a natural map to Ω classifying P is χ_P -/
theorem chi_unique (P : SubP Q) (χ' : PNat Q (OmegaP C))
    (h : ∀ c (x : (Q.obj c).car), P.P x ↔ (χ'.app c x).S (C.id c)) :
    ∀ c (x : (Q.obj c).car) d (f : C.Hom d c), (χ'.app c x).S f ↔ ((chi P).app c x).S f :=
  fun c x d f =>
    have n := χ'.nat f x d (C.id d)
    ⟨fun k => (h d (Q.map f x)).mpr (n.mpr ((χ'.app c x).resp (C.hsymm (C.id_comp f)) k)),
     fun k => (χ'.app c x).resp (C.id_comp f) (n.mp ((h d (Q.map f x)).mp k))⟩

end Classify

/-! ## Sheaf truth values -/

/-- a Grothendieck topology given as a nucleus on the sieves of each object -/
def Topology (C : ECat.{0, 0}) : Type := (c : C.Ob) → Forcing.Nucleus (SieveHA C c)

/-- the truth values of the sheaf subtopos at c: the closed sieves -/
def SheafOmega (J : Topology C) (c : C.Ob) : HA.{0} := (J c).fixHA

/-- the dense (double negation) topology -/
def dense (C : ECat.{0, 0}) : Topology C := fun c => Forcing.negneg (SieveHA C c)

/-- in the dense topology, sheaf truth values are Boolean -/
theorem dense_boolean (c : C.Ob) (A : (SheafOmega (dense C) c).car) :
    (SieveHA C c).le ((SieveHA C c).neg ((SieveHA C c).neg A.val)) A.val :=
  Forcing.negneg_boolean (SieveHA C c) A

end Sh

end Found

#print axioms Found.Sh.SieveHA
#print axioms Found.Sh.OmegaP
#print axioms Found.Sh.chi
#print axioms Found.Sh.chi_id
#print axioms Found.Sh.chi_unique
#print axioms Found.Sh.SheafOmega
#print axioms Found.Sh.dense
#print axioms Found.Sh.dense_boolean
