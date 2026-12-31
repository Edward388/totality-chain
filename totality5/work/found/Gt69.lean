/-
  T194 (classifying topos), part 69. found/Gt69 — the sheaf Ω_K of closed
  sieves: a sieve is closed when it contains every arrow along which it
  pulls back to a covering sieve. Closed sieves pulled back along arrows
  form a presheaf, and it is a K-sheaf (glue: g is in the glued sieve when
  the stages where the family contains the identity cover).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt68

namespace Found

namespace Gt

open Sh

variable {D : ECat.{0, 0}} (K : GTop D)

def ClosedS {c : D.Ob} (S : Sieve D c) : Prop := ∀ d (f : D.Hom d c), K.cov (pullS f S) → S.S f

theorem pull_comp_seq {c d e : D.Ob} (f : D.Hom d c) (g : D.Hom e d) (S : Sieve D c) :
    SEq (pullS g (pullS f S)) (pullS (D.comp g f) S) := fun _ h =>
  ⟨fun x => S.resp (D.assoc h g f) x, fun x => S.resp (D.hsymm (D.assoc h g f)) x⟩

/-- the presheaf of closed sieves -/
def OmP : Psh.{0, 0, 0} D where
  obj c := ⟨{S : Sieve D c // ClosedS K S}, fun S T => SEq S.1 T.1, fun _ _ _ => Iff.rfl,
    fun h d f => (h d f).symm, fun h k d f => (h d f).trans (k d f)⟩
  map f S := ⟨pullS f S.1, fun _ g h => S.2 _ _ (K.resp (pull_comp_seq f g S.1) h)⟩
  map_eqv f _ _ h _ g := h _ (D.comp g f)
  map_resp S h _ g := ⟨fun x => S.1.resp (D.comp_resp (D.hrefl g) h) x, fun x => S.1.resp (D.comp_resp (D.hrefl g) (D.hsymm h)) x⟩
  map_id _ S _ g := ⟨fun x => S.1.resp (D.comp_id g) x, fun x => S.1.resp (D.hsymm (D.comp_id g)) x⟩
  map_comp f g S _ h := ⟨fun x => S.1.resp (D.hsymm (D.assoc h f g)) x, fun x => S.1.resp (D.assoc h f g) x⟩

section Glue

variable {c : D.Ob} (R : Sieve D c) (m : MFam (OmP K) R)

/-- the family contains the identity at the arrow a -/
def MemX {e : D.Ob} (a : D.Hom e c) : Prop := ∃ hR : R.S a, (m.x a hR).1.S (D.id e)

theorem memX_resp {e : D.Ob} {a b : D.Hom e c} (h : D.heq a b) (x : MemX K R m a) : MemX K R m b :=
  match x with
  | ⟨hR, hx⟩ => ⟨R.resp h hR, (m.resp hR (R.resp h hR) h _ (D.id e)).1 hx⟩

/-- MemX at a restriction of a member -/
theorem memX_of {e e' : D.Ob} (a : D.Hom e c) (hR : R.S a) (k : D.Hom e' e) (hk : (m.x a hR).1.S k) :
    MemX K R m (D.comp k a) :=
  ⟨R.stable hR k, (m.compat a hR k _ (D.id e')).2 ((m.x a hR).1.resp (D.hsymm (D.id_comp k)) hk)⟩

theorem memX_to {e e' : D.Ob} (a : D.Hom e c) (hR : R.S a) (k : D.Hom e' e) (x : MemX K R m (D.comp k a)) :
    (m.x a hR).1.S k :=
  match x with
  | ⟨hR', hx⟩ => (m.x a hR).1.resp (D.id_comp k) ((m.compat a hR k _ (D.id e')).1
      ((m.resp hR' (R.stable hR k) (D.hrefl _) _ (D.id e')).1 hx))

def GSv {e : D.Ob} (g : D.Hom e c) : Sieve D e where
  S := fun {_} h => MemX K R m (D.comp h g)
  resp := fun e x => memX_resp K R m (D.comp_resp e (D.hrefl g)) x
  stable := fun {_ _} {h} x k => match x with
    | ⟨hR, hx⟩ => memX_resp K R m (D.hsymm (D.assoc k h g))
        (memX_of K R m (D.comp h g) hR k (((m.x _ hR).1).resp (D.comp_id k) (((m.x _ hR).1).stable hx k)))

def glueS : Sieve D c where
  S := fun {_} g => K.cov (GSv K R m g)
  resp := fun {_} {f g} e h => K.resp (S := GSv K R m f) (T := GSv K R m g) (fun _ k => ⟨memX_resp K R m (D.comp_resp (D.hrefl k) e),
    memX_resp K R m (D.comp_resp (D.hrefl k) (D.hsymm e))⟩) h
  stable := fun {_ _} {g} h k => cov_mono K (K.pull k h) (fun _ j x => memX_resp K R m (D.assoc j k g) x)

theorem glueS_closed : ClosedS K (glueS K R m) := fun _ g h =>
  K.trans h (fun _ k hk => cov_mono K hk (fun _ j x => memX_resp K R m (D.hsymm (D.assoc j k g)) x))

end Glue

theorem omP_sheaf : IsSheaf K (OmP K) := by
  intro c R hR m
  refine ⟨⟨⟨glueS K R m, glueS_closed K R m⟩, fun d f hf e h => ⟨fun x => ?_, fun x => ?_⟩⟩, fun a b ha hb e g => ?_⟩
  · refine (m.x f hf).2 e h (cov_mono K x (fun _ k y => ?_))
    exact memX_to K R m f hf (D.comp k h) (memX_resp K R m (D.hsymm (D.assoc k h f)) y)
  · exact cov_mono K (K.top e) (fun _ k _ => memX_resp K R m (D.assoc k h f)
      (memX_of K R m f hf (D.comp k h) ((m.x f hf).1.stable x k)))
  · have dir : ∀ (a b : ((OmP K).obj c).car), Amalg (OmP K) m a → Amalg (OmP K) m b →
        a.1.S g → b.1.S g := fun a b ha hb x =>
      b.2 e g (cov_mono K (K.pull g hR) (fun e' h hRh => by
        have xa : (pullS (D.comp h g) a.1).S (D.id e') := a.1.resp (D.hsymm (D.id_comp _)) (a.1.stable x h)
        have xm := (ha e' (D.comp h g) hRh e' (D.id e')).1 xa
        have xb := (hb e' (D.comp h g) hRh e' (D.id e')).2 xm
        exact b.1.resp (D.id_comp _) xb))
    exact ⟨dir a b ha hb, dir b a hb ha⟩

end Gt

end Found

#print axioms Found.Gt.OmP
#print axioms Found.Gt.glueS_closed
#print axioms Found.Gt.omP_sheaf
#print axioms Found.Gt.pull_comp_seq
#print axioms Found.Gt.memX_resp
#print axioms Found.Gt.memX_of
#print axioms Found.Gt.memX_to
