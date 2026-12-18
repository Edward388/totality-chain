/-
  lang/PDSign2 — SC_MAP step S4d: twisting a whole ladder by signs (lang/PDSign). In the Mayer–Vietoris ladder the
  square of the connecting map commutes up to sg n (lang/PDLadderC.sq_cnt); twisting the vertical map after it by n
  signs (PDSign.comm_sgn) forces twisting the next ones too. A strictly commuting square stays commuting when both
  vertical maps are twisted by the same n (comm_sgn2; a map of objects commutes with the twist, hom_sgn), and an
  isomorphism on classes for the twisted map is one for the map itself (mono_unsgn, epi_unsgn; the twist of a
  cocycle in the source, z_sgn, src_sgn). So the five lemma for the twisted ladder gives the statement for the
  original vertical map.
    hom_sgn, comm_sgn2, z_sgn, src_sgn, mono_unsgn, epi_unsgn
  Lean 4 core plus lang/PDSign; proofs by hand (lib_ring), no axioms.
-/
import lang.PDSign

namespace PDSign2

open DetChain LibRing FiveLemF PDSign

section
variable {R : Type} {K : CRing R}

/-- a map of objects applied to a twisted input is the twisted output. -/
theorem hom_sgn {D E G : Type} {T : SQ K E} {W : SQ K G} (g : Hom T W) (f : (D → R) → E → R) :
    ∀ (n : Nat) (x : D → R) (e : G), g.f (sgnF K f n x) e = K.mul (SimpCob.sg K n) (g.f (f x) e)
  | 0, x, e => by
    show g.f (f x) e = K.mul K.one (g.f (f x) e)
    lib_ring
  | n + 1, x, e => by
    show g.f (fun d => K.neg (sgnF K f n x d)) e = K.mul (K.neg (SimpCob.sg K n)) (g.f (f x) e)
    rw [g.neg, hom_sgn g f n x e]
    lib_ring

/-- **a commuting square stays commuting with both vertical maps twisted by n.** -/
theorem comm_sgn2 {D1 D2 E1 E2 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {T1 : SQ K E1} {T2 : SQ K E2} (g : Hom S1 S2)
    (f1 : Hom S1 T1) (f2 : Hom S2 T2) (g' : Hom T1 T2) (n : Nat) (h : Comm g f1 f2 g') :
    Comm g (sgnHom f1 n) (sgnHom f2 n) g' := fun x hx =>
  T2.bext _ _ (fun e => by
    show K.mul (SimpCob.sg K n) (K.add (f2.f (g.f x) e) (K.neg (g'.f (f1.f x) e)))
      = K.add (sgnF K f2.f n (g.f x) e) (K.neg (g'.f (sgnF K f1.f n x) e))
    rw [sgnF_val K f2.f n (g.f x) e, hom_sgn g' f1.f n x e]
    lib_ring) (bd_sg T2 n _ (h x hx))

/-- the twist of a cocycle is a cocycle. -/
theorem z_sgn {D : Type} (S : SQ K D) : ∀ (n : Nat) (x : D → R), S.Z x → S.Z (sgnF K (fun a => a) n x)
  | 0, _, h => h
  | n + 1, x, h => S.zneg _ (z_sgn S n x h)

/-- a map applied to the twisted input. -/
theorem src_sgn {D E : Type} {S : SQ K D} {T : SQ K E} (f : Hom S T) :
    ∀ (n : Nat) (x : D → R) (e : E), f.f (sgnF K (fun a => a) n x) e = sgnF K f.f n x e
  | 0, _, _ => rfl
  | n + 1, x, e => by
    show f.f (fun d => K.neg (sgnF K (fun a => a) n x d)) e = K.neg (sgnF K f.f n x e)
    rw [f.neg, src_sgn f n x e]

/-- **injective on classes after the twist ⇒ before.** -/
theorem mono_unsgn {D E : Type} {S : SQ K D} {T : SQ K E} (f : Hom S T) (n : Nat) (hm : Mono (sgnHom f n)) :
    Mono f := fun x hx hb =>
  hm x hx (T.bext _ _ (fun e => (sgnF_val K f.f n x e).symm) (bd_sg T n _ hb))

/-- **surjective on classes after the twist ⇒ before.** -/
theorem epi_unsgn {D E : Type} {S : SQ K D} {T : SQ K E} (f : Hom S T) (n : Nat) (he : Epi (sgnHom f n)) :
    Epi f := fun y hy => by
  obtain ⟨x, hx, hq⟩ := he y hy
  refine ⟨sgnF K (fun a => a) n x, z_sgn S n x hx, T.bext _ _ (fun e => ?_) hq⟩
  show K.add (y e) (K.neg (sgnF K f.f n x e)) = K.add (y e) (K.neg (f.f (sgnF K (fun a => a) n x) e))
  rw [src_sgn f n x e]

end

end PDSign2

#print axioms PDSign2.hom_sgn
#print axioms PDSign2.comm_sgn2
#print axioms PDSign2.z_sgn
#print axioms PDSign2.src_sgn
#print axioms PDSign2.mono_unsgn
#print axioms PDSign2.epi_unsgn
