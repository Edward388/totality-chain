/-
  lang/PDSign — SC_MAP step S4d: squares of the duality ladder that commute up to a sign (lang/PDLadderC.sq_cnt,
  lang/PDLadderD.sq_dif) made strictly commuting for the five lemma of lang/FiveLemF. For a pointwise additive map
  f between cochain objects, the signed map
      sgnF f 0 = f,    sgnF f (n+1) = − sgnF f n      (pointwise; sgnF f n a e = sg n · f a e, sgnF_val)
  is again a map (sgnHom; cocycles and coboundaries are closed under −), it is injective (surjective) on classes
  when f is (mono_sgn, epi_sgn), and a square f2 ∘ g ~ sg n · (g′ ∘ f1) commutes with sgnHom f2 n in place of f2
  (comm_sgn, sg n · sg n = 1). So the vertical maps of the ladder can be twisted by signs and the five lemma applies.
    sgnF, sgnF_val, sgn_add, sgn_neg, sgn_mz, sgn_mb, sgnHom, sg_sq', bd_neg_neg, bd_sg, mono_sgn, epi_sgn, comm_sgn
  Lean 4 core plus lang/FiveLemF, lang/SimpCob; proofs by hand (lib_ring), no axioms.
-/
import lang.FiveLemF
import lang.SimpCob
import lib.RingTac

namespace PDSign

open DetChain LibRing FiveLemF

section
variable {R : Type} (K : CRing R)

/-- the map f with its sign flipped n times, pointwise. -/
def sgnF {D E : Type} (f : (D → R) → E → R) : Nat → (D → R) → E → R
  | 0 => f
  | n + 1 => fun a e => K.neg (sgnF f n a e)

theorem sgnF_val {D E : Type} (f : (D → R) → E → R) :
    ∀ (n : Nat) (a : D → R) (e : E), sgnF K f n a e = K.mul (SimpCob.sg K n) (f a e)
  | 0, a, e => by
    show f a e = K.mul K.one (f a e)
    lib_ring
  | n + 1, a, e => by
    show K.neg (sgnF K f n a e) = K.mul (K.neg (SimpCob.sg K n)) (f a e)
    rw [sgnF_val f n a e]
    lib_ring

theorem sg_sq' : ∀ n : Nat, K.mul (SimpCob.sg K n) (SimpCob.sg K n) = K.one
  | 0 => by
    show K.mul K.one K.one = K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.neg (SimpCob.sg K n)) (K.neg (SimpCob.sg K n)) = K.one
    rw [← sg_sq' n]
    lib_ring

end

section
variable {R : Type} {K : CRing R}

theorem sgn_add {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) :
    ∀ (n : Nat) (a b : D → R) (e : E),
      sgnF K φ.f n (fun d => K.add (a d) (b d)) e = K.add (sgnF K φ.f n a e) (sgnF K φ.f n b e)
  | 0, a, b, e => φ.add a b e
  | n + 1, a, b, e => by
    show K.neg (sgnF K φ.f n (fun d => K.add (a d) (b d)) e)
      = K.add (K.neg (sgnF K φ.f n a e)) (K.neg (sgnF K φ.f n b e))
    rw [sgn_add φ n a b e]
    lib_ring

theorem sgn_neg {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) :
    ∀ (n : Nat) (a : D → R) (e : E), sgnF K φ.f n (fun d => K.neg (a d)) e = K.neg (sgnF K φ.f n a e)
  | 0, a, e => φ.neg a e
  | n + 1, a, e => by
    show K.neg (sgnF K φ.f n (fun d => K.neg (a d)) e) = K.neg (K.neg (sgnF K φ.f n a e))
    rw [sgn_neg φ n a e]

theorem sgn_mz {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) :
    ∀ (n : Nat) (a : D → R), S.Z a → T.Z (sgnF K φ.f n a)
  | 0, a, h => φ.mz a h
  | n + 1, a, h => T.zneg _ (sgn_mz φ n a h)

theorem sgn_mb {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) :
    ∀ (n : Nat) (a : D → R), S.Bd a → T.Bd (sgnF K φ.f n a)
  | 0, a, h => φ.mb a h
  | n + 1, a, h => T.bneg _ (sgn_mb φ n a h)

/-- the signed map. -/
def sgnHom {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) (n : Nat) : Hom S T where
  f := sgnF K φ.f n
  add := sgn_add φ n
  neg := sgn_neg φ n
  mz := sgn_mz φ n
  mb := sgn_mb φ n

theorem bd_neg_neg {E : Type} (T : SQ K E) (y : E → R) (h : T.Bd (fun e => K.neg (y e))) : T.Bd y :=
  T.bext _ _ (fun e => by
    show K.neg (K.neg (y e)) = y e
    lib_ring) (T.bneg _ h)

theorem mono_sgn {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) (hm : Mono φ) :
    ∀ n : Nat, Mono (sgnHom φ n)
  | 0 => hm
  | n + 1 => fun x hx hb => mono_sgn φ hm n x hx (bd_neg_neg T _ hb)

theorem epi_sgn {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) (he : Epi φ) :
    ∀ n : Nat, Epi (sgnHom φ n)
  | 0 => he
  | n + 1 => fun y hy => by
    obtain ⟨x, hx, hq⟩ := epi_sgn φ he n (fun e => K.neg (y e)) (T.zneg _ hy)
    refine ⟨x, hx, ?_⟩
    show T.Bd (fun e => K.add (y e) (K.neg (K.neg (sgnF K φ.f n x e))))
    exact T.bext _ _ (fun e => by
      show K.neg (K.add (K.neg (y e)) (K.neg (sgnF K φ.f n x e))) = K.add (y e) (K.neg (K.neg (sgnF K φ.f n x e)))
      lib_ring) (T.bneg _ hq)

theorem bd_sg {E : Type} (T : SQ K E) : ∀ (n : Nat) (y : E → R), T.Bd y → T.Bd (fun e => K.mul (SimpCob.sg K n) (y e))
  | 0, y, h => T.bext _ _ (fun e => by
      show y e = K.mul K.one (y e)
      lib_ring) h
  | n + 1, y, h => T.bext _ _ (fun e => by
      show K.neg (K.mul (SimpCob.sg K n) (y e)) = K.mul (K.neg (SimpCob.sg K n)) (y e)
      lib_ring) (T.bneg _ (bd_sg T n y h))

/-- **a square commuting up to sg n commutes after twisting the vertical map by n signs.** -/
theorem comm_sgn {D1 D2 E1 E2 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {T1 : SQ K E1} {T2 : SQ K E2} (g : Hom S1 S2)
    (f1 : Hom S1 T1) (f2 : Hom S2 T2) (g' : Hom T1 T2) (n : Nat)
    (h : ∀ x, S1.Z x → Eqv T2 (f2.f (g.f x)) (fun e => K.mul (SimpCob.sg K n) (g'.f (f1.f x) e))) :
    Comm g f1 (sgnHom f2 n) g' := fun x hx =>
  T2.bext _ _ (fun e => by
    show K.mul (SimpCob.sg K n) (K.add (f2.f (g.f x) e) (K.neg (K.mul (SimpCob.sg K n) (g'.f (f1.f x) e))))
      = K.add (sgnF K f2.f n (g.f x) e) (K.neg (g'.f (f1.f x) e))
    rw [sgnF_val K f2.f n (g.f x) e]
    have hs := sg_sq' K n
    calc K.mul (SimpCob.sg K n) (K.add (f2.f (g.f x) e) (K.neg (K.mul (SimpCob.sg K n) (g'.f (f1.f x) e))))
        = K.add (K.mul (SimpCob.sg K n) (f2.f (g.f x) e))
          (K.neg (K.mul (K.mul (SimpCob.sg K n) (SimpCob.sg K n)) (g'.f (f1.f x) e))) := by lib_ring
      _ = K.add (K.mul (SimpCob.sg K n) (f2.f (g.f x) e)) (K.neg (g'.f (f1.f x) e)) := by
        rw [hs]
        lib_ring)
    (bd_sg T2 n _ (h x hx))

end

end PDSign

#print axioms PDSign.sgnF
#print axioms PDSign.sgnF_val
#print axioms PDSign.sg_sq'
#print axioms PDSign.sgn_add
#print axioms PDSign.sgn_neg
#print axioms PDSign.sgn_mz
#print axioms PDSign.sgn_mb
#print axioms PDSign.sgnHom
#print axioms PDSign.bd_neg_neg
#print axioms PDSign.bd_sg
#print axioms PDSign.mono_sgn
#print axioms PDSign.epi_sgn
#print axioms PDSign.comm_sgn
