/-
  ym/LocAlg — T45C-g5 step g5-9e: the local observables form an algebra.  IsLoc F says that F (one polynomial for every
  periodic box) lives on finitely many links, is bounded by some constant in every large box, and is the same
  observable in all large boxes.  Constants, sums, products and finite linear combinations of products of such F are
  again of this kind, and after division by a constant every one satisfies the hypothesis ym/LocFam.Loc of the
  infinite-volume gap inequality (ym/LocInf.loc_inf).  So the inequality holds for every finite family
  Σ_i c_i Π_j F_ij of local observables, as in the mass-gap clause MassGapG of stmt/clay/YMClay (there for the
  renormalised continuum family, here at fixed strong coupling).
    LocA          a local observable with bound A on given links
    la_C, la_add, la_mul, la_mono   constants, sums, products, enlarging the data
    IsLoc, il_C, il_add, il_mul, il_scale, il_prod, il_fam   **closure, up to finite families**
    il_norm       **a positive multiple of F satisfies Loc**
    gap_fam       the infinite-volume gap inequality for a positive multiple of any F with IsLoc F
  Lean 4 core only, no axioms.
-/
import ym.StrongC
import ym.BdSign
import ym.Cube
import ym.ChangeVar2D

namespace LocAlg

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep BoxConv PlaqMap BoxMap LinkShift LocBox LocFam LocInf GapInf

theorem linkP_mono (N H : Nat) (P Q' : Lnk → Prop) (hPQ : ∀ l, P l → Q' l) (F : MP) (hF : ThetaDep.VarsIn (LinkP N H P) F) :
    ThetaDep.VarsIn (LinkP N H Q') F := fun t ht v hv => by
  obtain ⟨t0, c1, c2, c3, μ, r, h, e⟩ := hF t ht v hv
  exact ⟨t0, c1, c2, c3, μ, r, hPQ _ h, e⟩

theorem shP_mono (P Q' : Lnk → Prop) (k : Nat) (hPQ : ∀ l, P l → Q' l) (l : Lnk) (h : shP P k l) : shP Q' k l := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, hPQ _ h1, h2⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- a local observable with bound A on the links Lk -/
structure LocA (A : Q) (w m : Nat) (Lk : List Lnk) (F : Nat → MP) : Prop where
  lb : LB m w Lk
  vars : ∀ K, w ≤ K + 1 → ThetaDep.VarsIn (LinkP G.N (K + 1) (shP (fun x => memL x Lk) 0)) (F (K + 1))
  bd : ∀ K, w ≤ K + 1 → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) A (F (K + 1))
  same : ∀ K d, w ≤ K + 1 → ∀ ρ, evP ρ (F (K + 1 + d)) = evP (ρE G.N (K + 1) d ρ) (F (K + 1))

/-- **enlarging the data** -/
theorem la_mono (A A' : Q) (w w' m m' : Nat) (Lk Lk' : List Lnk) (F : Nat → MP) (hA : ratO.le A A') (hw : w ≤ w') (hm : m ≤ m')
    (hL : ∀ l, memL l Lk → memL l Lk') (hL' : LB m' w' Lk') (l : LocA G h hh A w m Lk F) : LocA G h hh A' w' m' Lk' F where
  lb := hL'
  vars := fun K hK => linkP_mono _ _ _ _ (shP_mono _ _ 0 hL) _ (l.vars K (Nat.le_trans hw hK))
  bd := fun K hK => BoundE.bd_mono ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) A A' _ hA (l.bd K (Nat.le_trans hw hK))
  same := fun K d hK => l.same K d (Nat.le_trans hw hK)

/-- **constants** -/
theorem la_C (A c : Q) (h1 : ratO.le ratR.zero (ratR.add A (ratR.neg c))) (h2 : ratO.le ratR.zero (ratR.add A c)) :
    LocA G h hh A 0 0 [] (fun _ => mpC c) where
  lb := ⟨fun _ hl => False.elim hl, fun _ hl => False.elim hl⟩
  vars := fun K _ => fun t ht u hu => by
    change t ∈ [(c, ([] : List Nat))] at ht
    cases ht with
    | head => exact nomatch hu
    | tail _ h => exact nomatch h
  bd := fun K _ => by
    have c1 := (HaarGenE.haarGen G h hh (nLinks (K + 1))).cert_const _ h1
    have c2 := (HaarGenE.haarGen G h hh (nLinks (K + 1))).cert_const _ h2
    constructor
    · refine (HaarGenE.haarGen G h hh (nLinks (K + 1))).cert_ext _ _ (fun y => ?_) c1
      show _ = (HaarGenE.haarGen G h hh (nLinks (K + 1))).ev ((HaarGenE.haarGen G h hh (nLinks (K + 1))).add
        ((HaarGenE.haarGen G h hh (nLinks (K + 1))).const A) ((HaarGenE.haarGen G h hh (nLinks (K + 1))).neg
        ((HaarGenE.haarGen G h hh (nLinks (K + 1))).const c))) y
      rw [HaarE.HaarE.ev_add, HaarE.HaarE.ev_neg, HaarE.HaarE.ev_const, HaarE.HaarE.ev_const, HaarE.HaarE.ev_const]
    · refine (HaarGenE.haarGen G h hh (nLinks (K + 1))).cert_ext _ _ (fun y => ?_) c2
      show _ = (HaarGenE.haarGen G h hh (nLinks (K + 1))).ev ((HaarGenE.haarGen G h hh (nLinks (K + 1))).add
        ((HaarGenE.haarGen G h hh (nLinks (K + 1))).const A) ((HaarGenE.haarGen G h hh (nLinks (K + 1))).const c)) y
      rw [HaarE.HaarE.ev_add, HaarE.HaarE.ev_const, HaarE.HaarE.ev_const, HaarE.HaarE.ev_const]
  same := fun K d _ ρ => by
    show evP ρ (mpC c) = evP (ρE G.N (K + 1) d ρ) (mpC c)
    rw [evP_C, evP_C]

/-- sums on the same data -/
theorem la_add (A B : Q) (w m : Nat) (Lk : List Lnk) (F F' : Nat → MP) (l : LocA G h hh A w m Lk F)
    (l' : LocA G h hh B w m Lk F') : LocA G h hh (ratR.add A B) w m Lk (fun H => mpAdd (F H) (F' H)) where
  lb := l.lb
  vars := fun K hK => ThetaDep.vars_app _ _ _ (l.vars K hK) (l'.vars K hK)
  bd := fun K hK => BoundE.bd_add ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) A B _ _ (l.bd K hK) (l'.bd K hK)
  same := fun K d hK ρ => by
    show evP ρ (mpAdd (F (K + 1 + d)) (F' (K + 1 + d))) = evP (ρE G.N (K + 1) d ρ) (mpAdd (F (K + 1)) (F' (K + 1)))
    rw [evP_add, evP_add, l.same K d hK ρ, l'.same K d hK ρ]

/-- products on the same data -/
theorem la_mul (A B : Q) (w m : Nat) (Lk : List Lnk) (F F' : Nat → MP) (l : LocA G h hh A w m Lk F)
    (l' : LocA G h hh B w m Lk F') : LocA G h hh (ratR.mul A B) w m Lk (fun H => mpMul (F H) (F' H)) where
  lb := l.lb
  vars := fun K hK => ThetaDep.vars_mul _ _ _ (l.vars K hK) (l'.vars K hK)
  bd := fun K hK => BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) A B _ _ (l.bd K hK) (l'.bd K hK)
  same := fun K d hK ρ => by
    show evP ρ (mpMul (F (K + 1 + d)) (F' (K + 1 + d))) = evP (ρE G.N (K + 1) d ρ) (mpMul (F (K + 1)) (F' (K + 1)))
    rw [evP_mul, evP_mul, l.same K d hK ρ, l'.same K d hK ρ]

/-! ## closure -/

/-- F is a local observable, for some data -/
def IsLoc (F : Nat → MP) : Prop := ∃ (A : Q) (w m : Nat) (Lk : List Lnk), ratO.le ratR.zero A ∧ LocA G h hh A w m Lk F

theorem lb_app {m m' w w' : Nat} {Lk Lk' : List Lnk} (l : LB m w Lk) (l' : LB m' w' Lk') : LB (m + m') (w + w') (Lk ++ Lk') :=
  ⟨fun x hx => (ChangeVar2D.memL_app x Lk Lk' hx).elim (fun q => Nat.le_trans (l.tm x q) (Nat.le_add_right m m'))
      (fun q => Nat.le_trans (l'.tm x q) (Nat.le_add_left m' m)),
    fun x hx => (ChangeVar2D.memL_app x Lk Lk' hx).elim
      (fun q => ⟨Nat.lt_of_lt_of_le (l.sp x q).1 (Nat.le_add_right w w'), Nat.lt_of_lt_of_le (l.sp x q).2.1 (Nat.le_add_right w w'),
        Nat.lt_of_lt_of_le (l.sp x q).2.2 (Nat.le_add_right w w')⟩)
      (fun q => ⟨Nat.lt_of_lt_of_le (l'.sp x q).1 (Nat.le_add_left w' w), Nat.lt_of_lt_of_le (l'.sp x q).2.1 (Nat.le_add_left w' w),
        Nat.lt_of_lt_of_le (l'.sp x q).2.2 (Nat.le_add_left w' w)⟩)⟩

/-- two local observables on common data -/
theorem common (F F' : Nat → MP) (l : IsLoc G h hh F) (l' : IsLoc G h hh F') : ∃ (A B : Q) (w m : Nat) (Lk : List Lnk),
    ratO.le ratR.zero A ∧ ratO.le ratR.zero B ∧ LocA G h hh A w m Lk F ∧ LocA G h hh B w m Lk F' := by
  obtain ⟨A, w, m, Lk, hA, l⟩ := l
  obtain ⟨B, w', m', Lk', hB, l'⟩ := l'
  have q := lb_app l.lb l'.lb
  exact ⟨A, B, w + w', m + m', Lk ++ Lk', hA, hB,
    la_mono G h hh A A w (w + w') m (m + m') Lk (Lk ++ Lk') F (ratO.le_refl _) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (fun x hx => Cube.memL_append_l Lk Lk' x hx) q l,
    la_mono G h hh B B w' (w + w') m' (m + m') Lk' (Lk ++ Lk') F' (ratO.le_refl _) (Nat.le_add_left _ _) (Nat.le_add_left _ _)
      (fun x hx => Cube.memL_append_r Lk Lk' x hx) q l'⟩

theorem il_C (c : Q) : IsLoc G h hh (fun _ => mpC c) := by
  cases ratO.le_total ratR.zero c with
  | inl g =>
    exact ⟨c, 0, 0, [], g, la_C G h hh c c (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (ratO.le_refl ratR.zero))
      (TMZ.nn_add ratR ratO _ _ g g)⟩
  | inr g =>
    have g' : ratO.le ratR.zero (ratR.neg c) := TMZ.nn_eq ratR ratO _ _ (by lib_ring) (StrongC.sub0 g)
    exact ⟨ratR.neg c, 0, 0, [], g', la_C G h hh (ratR.neg c) c (TMZ.nn_add ratR ratO _ _ g' g')
      (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (ratO.le_refl ratR.zero))⟩

theorem il_add (F F' : Nat → MP) (l : IsLoc G h hh F) (l' : IsLoc G h hh F') : IsLoc G h hh (fun H => mpAdd (F H) (F' H)) := by
  obtain ⟨A, B, w, m, Lk, hA, hB, q, q'⟩ := common G h hh F F' l l'
  exact ⟨_, w, m, Lk, TMZ.nn_add ratR ratO _ _ hA hB, la_add G h hh A B w m Lk F F' q q'⟩

theorem il_mul (F F' : Nat → MP) (l : IsLoc G h hh F) (l' : IsLoc G h hh F') : IsLoc G h hh (fun H => mpMul (F H) (F' H)) := by
  obtain ⟨A, B, w, m, Lk, hA, hB, q, q'⟩ := common G h hh F F' l l'
  exact ⟨_, w, m, Lk, ratO.mul_nonneg _ _ hA hB, la_mul G h hh A B w m Lk F F' q q'⟩

theorem il_scale (c : Q) (F : Nat → MP) (l : IsLoc G h hh F) : IsLoc G h hh (fun H => mpMul (mpC c) (F H)) :=
  il_mul G h hh (fun _ => mpC c) F (il_C G h hh c) l

/-- the product of a list of observables -/
def prodF (H : Nat) : List (Nat → MP) → MP
  | [] => mpC ratR.one
  | F :: r => mpMul (F H) (prodF H r)

/-- the finite family Σ_i c_i Π_j F_ij -/
def famF (H : Nat) : List (Q × List (Nat → MP)) → MP
  | [] => mpC ratR.zero
  | t :: r => mpAdd (mpMul (mpC t.1) (prodF H t.2)) (famF H r)

theorem il_prod : ∀ Fs : List (Nat → MP), (∀ F, F ∈ Fs → IsLoc G h hh F) → IsLoc G h hh (fun H => prodF H Fs)
  | [], _ => il_C G h hh ratR.one
  | F :: r, q => il_mul G h hh F (fun H => prodF H r) (q F (List.Mem.head _)) (il_prod r (fun F' h' => q F' (List.Mem.tail _ h')))

/-- **finite families of products of local observables are local observables** -/
theorem il_fam : ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
    IsLoc G h hh (fun H => famF H fam)
  | [], _ => il_C G h hh ratR.zero
  | t :: r, q => il_add G h hh (fun H => mpMul (mpC t.1) (prodF H t.2)) (fun H => famF H r)
      (il_scale G h hh t.1 (fun H => prodF H t.2) (il_prod G h hh t.2 (q t (List.Mem.head _))))
      (il_fam r (fun t' h' => q t' (List.Mem.tail _ h')))

/-- **a positive multiple of every local observable satisfies the hypothesis of the gap inequality** -/
theorem il_norm (F : Nat → MP) (l : IsLoc G h hh F) : ∃ (a : Q) (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk), qpos a ∧ 0 < w ∧
    Loc G h hh w m (l0 :: Lk0) (fun H => mpMul (mpC a) (F H)) := by
  obtain ⟨A, w, m, Lk, hA, l⟩ := l
  have hB1 : ratO.le ratR.one (ratR.add ratR.one A) := StrongC.le_of _ _ A (by lib_ring) hA
  have hB0 := ratO.le_trans _ _ _ one_nn hB1
  have hBne : ratR.add ratR.one A ≠ ratR.zero := fun e => by
    rw [e] at hB1
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ hB1 one_nn)
  have hBi : ratR.mul (ratR.add ratR.one A) (invQ (ratR.add ratR.one A)) = ratR.one := mul_invQ (ratR.add ratR.one A) hBne
  have ha0 := PlaqW.inv_nn (ratR.add ratR.one A) hB0 hBne
  generalize invQ (ratR.add ratR.one A) = a at hBi ha0
  have hane : a ≠ ratR.zero := fun e => by
    rw [e] at hBi
    exact HaarGenS.one_ne (hBi.symm.trans (by lib_ring))
  have haA : ratO.le (ratR.mul a A) ratR.one := by
    refine StrongC.le_of _ _ a ?_ ha0
    have t : ratR.add ratR.one (ratR.neg (ratR.mul a A)) = ratR.add (ratR.mul (ratR.add ratR.one A) a) (ratR.neg (ratR.mul a A)) := by
      rw [hBi]
    rw [t]
    lib_ring
  have lb : LB m (w + 1) ((0, 0, 0, 0, 0) :: Lk) :=
    ⟨fun x hx => hx.elim (fun e => by rw [e]; exact Nat.zero_le m) (fun q => l.lb.tm x q),
      fun x hx => hx.elim (fun e => by rw [e]; exact ⟨Nat.succ_pos w, Nat.succ_pos w, Nat.succ_pos w⟩)
        (fun q => (lb_mono (Nat.le_succ w) l.lb).sp x q)⟩
  have l2 := la_mono G h hh A A w (w + 1) m m Lk ((0, 0, 0, 0, 0) :: Lk) F (ratO.le_refl _) (Nat.le_succ w) (Nat.le_refl m)
    (fun _ hx => Or.inr hx) lb l
  refine ⟨a, w + 1, m, (0, 0, 0, 0, 0), Lk, ⟨nn0 ha0, hane⟩, Nat.succ_pos w, ⟨lb, fun K hK => ?_, fun K hK => ?_, fun K d hK ρ => ?_⟩⟩
  · exact ThetaDep.vars_mul _ _ _ (fun t ht u hu => by
      change t ∈ [(a, ([] : List Nat))] at ht
      cases ht with
      | head => exact nomatch hu
      | tail _ h => exact nomatch h) (l2.vars K hK)
  · exact BoundE.bd_mono ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) (ratR.mul a A) ratR.one _ haA
      (BoundE.bd_scale ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) a A _ ha0 (l2.bd K hK))
  · show evP ρ (mpMul (mpC a) (F (K + 1 + d))) = evP (ρE G.N (K + 1) d ρ) (mpMul (mpC a) (F (K + 1)))
    rw [evP_mul, evP_mul, evP_C, evP_C, l2.same K d hK ρ]

end

/-- **the infinite-volume gap at strong coupling for finite families of local observables**, up to a positive factor -/
theorem gap_fam (u ρ : Q) (hu : qpos u) (hu1 : ratO.le u ratR.one)
    (h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))) (hρ0 : ratO.le ratR.zero ρ)
    (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 → ∀ (G : GG) (h : MP → Q) (hh : HaarOK G h),
      IsGroup G → (∀ f, f ∈ G.all → OnlyX G.N f) → 0 < G.N → 0 < 2 * G.N * G.N →
      ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
        ∃ (a : Q) (w m : Nat), qpos a ∧ ∀ a0 st : Nat,
          let X : Nat → MP := fun H => mpMul (mpC a) (famF H fam)
          RNonneg (rSub (rScale (pwR ratR ρ st)
              (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G X (a0 + 2)) (mir G X (a0 + 2))))
            (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G X (a0 + 2)) (mir G X (a0 + 2 + st)))) := by
  obtain ⟨β0, hβ0, H⟩ := StrongC.strong_gap u ρ hu hu1 h98 hρ0 hρ1 huρ
  refine ⟨β0, hβ0, fun β hβ hββ G h hh hgrp hOX hN hB fam hfam => ?_⟩
  obtain ⟨a, w, m, l0, Lk0, ha, hw, lc⟩ := il_norm G h hh _ (il_fam G h hh fam hfam)
  exact ⟨a, w, m, ha, fun a0 st => H β hβ hββ G h hh hgrp hOX hN hB w m l0 Lk0 _ hw lc a0 st⟩

end LocAlg

#print axioms LocAlg.la_mono
#print axioms LocAlg.la_C
#print axioms LocAlg.il_fam
#print axioms LocAlg.il_norm
#print axioms LocAlg.gap_fam
