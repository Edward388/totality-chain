/-
  T194 (classifying topos), part 1. found/Gt1 — Grothendieck topologies on
  an E-category (setoid hom-sets) and sheaves of setoids:
  * a topology assigns covering sieves; they respect sieve equality,
    contain the maximal sieve, are stable under pullback and transitive;
    hence the intersection of two covering sieves covers and any sieve
    containing a covering sieve covers;
  * matching families on a sieve, amalgamations, the sheaf condition
    (existence and uniqueness up to the setoid equality);
  * separated presheaves.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Sheaf

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}}

def maxS (c : C.Ob) : Sieve C c := ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

def pullS {c d : C.Ob} (f : C.Hom d c) (S : Sieve C c) : Sieve C d :=
  ⟨fun g => S.S (C.comp g f), fun e h => S.resp (C.lcong e f) h,
   fun h g => S.resp (C.hsymm (C.assoc _ _ _)) (S.stable h g)⟩

def meetS {c : C.Ob} (S T : Sieve C c) : Sieve C c :=
  ⟨fun f => S.S f ∧ T.S f, fun e h => ⟨S.resp e h.1, T.resp e h.2⟩, fun h g => ⟨S.stable h.1 g, T.stable h.2 g⟩⟩

def SEq {c : C.Ob} (S T : Sieve C c) : Prop := ∀ d (f : C.Hom d c), S.S f ↔ T.S f

structure GTop (C : ECat.{0, 0}) where
  cov : {c : C.Ob} → Sieve C c → Prop
  resp : ∀ {c} {S T : Sieve C c}, SEq S T → cov S → cov T
  top : ∀ c, cov (maxS c)
  pull : ∀ {c d} (f : C.Hom d c) {S : Sieve C c}, cov S → cov (pullS f S)
  trans : ∀ {c} {S R : Sieve C c}, cov S → (∀ d (f : C.Hom d c), S.S f → cov (pullS f R)) → cov R

variable (J : GTop C)

/-- a sieve containing a covering sieve covers -/
theorem cov_mono {c : C.Ob} {S R : Sieve C c} (hS : J.cov S) (h : ∀ d (f : C.Hom d c), S.S f → R.S f) : J.cov R :=
  J.trans hS (fun d f hf => J.resp (fun _ g => ⟨fun _ => R.stable (h d f hf) g, fun _ => trivial⟩) (J.top d))

/-- the intersection of two covering sieves covers -/
theorem cov_meet {c : C.Ob} {S T : Sieve C c} (hS : J.cov S) (hT : J.cov T) : J.cov (meetS S T) :=
  J.trans hS (fun _ f hf => J.resp (fun _ g => ⟨fun h => ⟨S.stable hf g, h⟩, fun h => h.2⟩) (J.pull f hT))

variable (P : Psh.{0, 0, 0} C)

/-- a matching family on S -/
structure MFam {c : C.Ob} (S : Sieve C c) where
  x : {d : C.Ob} → (f : C.Hom d c) → S.S f → (P.obj d).car
  resp : ∀ {d} {f f' : C.Hom d c} (hf : S.S f) (hf' : S.S f'), C.heq f f' → (P.obj d).eqv (x f hf) (x f' hf')
  compat : ∀ {d e} (f : C.Hom d c) (hf : S.S f) (g : C.Hom e d),
    (P.obj e).eqv (x (C.comp g f) (S.stable hf g)) (P.map g (x f hf))

def Amalg {c : C.Ob} {S : Sieve C c} (m : MFam P S) (a : (P.obj c).car) : Prop :=
  ∀ d (f : C.Hom d c) (hf : S.S f), (P.obj d).eqv (P.map f a) (m.x f hf)

def IsSheaf : Prop :=
  ∀ c (S : Sieve C c), J.cov S → ∀ m : MFam P S, (∃ a, Amalg P m a) ∧ ∀ a b, Amalg P m a → Amalg P m b → (P.obj c).eqv a b

def Separated : Prop :=
  ∀ c (S : Sieve C c), J.cov S → ∀ a b : (P.obj c).car,
    (∀ d (f : C.Hom d c), S.S f → (P.obj d).eqv (P.map f a) (P.map f b)) → (P.obj c).eqv a b

theorem sheaf_sep (h : IsSheaf J P) : Separated J P := fun c S hS a b hab =>
  let m : MFam P S := ⟨fun f _ => P.map f b, fun _ _ e => P.map_resp b e,
    fun f _ g => P.map_comp g f b⟩
  (h c S hS m).2 a b (fun d f hf => hab d f hf) (fun d _ _ => (P.obj d).refl _)

end Gt

end Found

#print axioms Found.Gt.cov_mono
#print axioms Found.Gt.cov_meet
#print axioms Found.Gt.sheaf_sep
