/-
  ym/LocLin — T45C-g5 step g5-9e: the connected infinite-volume correlation is quadratic in the observable,
      C(a O, a O*) = a² C(O, O*),
  so the positive factor a of ym/LocAlg.gap_fam drops out and the gap inequality at strong coupling holds for the finite
  families themselves.
    zx_smul, ew_smul    linearity of the weighted integrals and of the expectations of ym/BoxComp
    lo_smul, mir_smul   translates and mirror images of a multiple
    cpc_smul            the displayed equality
    rnn_unscale         RNonneg (c · s) and c > 0 give RNonneg s
    gap_fam1            **the infinite-volume gap at strong coupling for every finite family of local observables**
  Lean 4 core only, no axioms.
-/
import ym.LocAlg

namespace LocLin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep WilsonMatch DupAlgHE BoxComp BoxConv ThetaShiftP LocBox LocFam LocInf LocAlg GapInf

theorem assoc3 (a b c : Q) : ratR.mul (ratR.mul a b) c = ratR.mul a (ratR.mul b c) := by lib_ring

/-- linearity of the weighted integral in any certified Haar structure -/
theorem zxE_smul {Gt : Type} {L : Nat} (H : HaarE.HaarE ratR ratO Gt L) (w : Nat → H.A) (M : List Bool) (a : Q) (X X' : H.A)
    (e1 : ∀ y, H.ev X y = ratR.mul a (H.ev X' y)) : ZxE ratR ratO H w M X = ratR.mul a (ZxE ratR ratO H w M X') := by
  unfold ZxE
  rw [← HaarE.HaarE.I_smul]
  apply H.I_ext
  intro y
  rw [H.ev_mul, H.ev_mul, H.ev_mul, H.ev_const, e1 y]
  exact assoc3 _ _ _

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem zx_smul (L : Nat) (w : Nat → (HaarGenE.haarGen G h hh L).A) (M : List Bool) (a : Q) (X X' : MP)
    (e : PEq X (mpMul (mpC a) X')) :
    ZxE ratR ratO (HaarGenE.haarGen G h hh L) w M X = ratR.mul a (ZxE ratR ratO (HaarGenE.haarGen G h hh L) w M X') :=
  zxE_smul (HaarGenE.haarGen G h hh L) w M a X X' (fun y => by
    show evP _ X = ratR.mul a (evP _ X')
    rw [e _, evP_mul, evP_C]
    rfl)

theorem ew_smul (H : Nat) (β : Q) (N : Nat) (M : List Bool) (a : Q) (X X' : MP) (e : PEq X (mpMul (mpC a) X')) :
    Ew G h hh H β N M X = ratR.mul a (Ew G h hh H β N M X') := by
  unfold Ew OField.E
  exact (congrArg (fun z => ratR.mul z _) (zx_smul G h hh (nLinks H) _ M a X X' e)).trans (assoc3 _ _ _)

theorem lo_smul (a : Q) (F : Nat → MP) (t : Nat) : ∀ H, PEq (lo G (fun H => mpMul (mpC a) (F H)) t H) (mpMul (mpC a) (lo G F t H))
  | 0 => fun ρ => by
    show evP ρ (mpC ratR.zero) = evP ρ (mpMul (mpC a) (mpC ratR.zero))
    rw [evP_mul, evP_C, evP_C]
    show ratR.zero = ratR.mul a ratR.zero
    lib_ring
  | K + 1 => fun ρ => by
    show evP ρ (sPow G.N K t (mpMul (mpC a) (F (K + 1)))) = evP ρ (mpMul (mpC a) (sPow G.N K t (F (K + 1))))
    rw [sPow_itS, evP_mul, evP_mul, sPow_itS, evP_C, evP_C]

theorem mir_smul (a : Q) (F : Nat → MP) (t : Nat) : ∀ H, PEq (mir G (fun H => mpMul (mpC a) (F H)) t H) (mpMul (mpC a) (mir G F t H))
  | 0 => fun ρ => by
    show evP ρ (mpC ratR.zero) = evP ρ (mpMul (mpC a) (mpC ratR.zero))
    rw [evP_mul, evP_C, evP_C]
    show ratR.zero = ratR.mul a ratR.zero
    lib_ring
  | K + 1 => fun ρ => by
    show evP ρ (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K t (mpMul (mpC a) (F (K + 1))))) =
      evP ρ (mpMul (mpC a) (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K t (F (K + 1)))))
    rw [evP_subst, sPow_itS, evP_mul, evP_mul, evP_subst, sPow_itS, evP_C, evP_C]

/-- **the connected correlation is quadratic** -/
theorem cpc_smul (β : Q) (h0 : Nat) (a : Q) (X Y X' Y' : Nat → MP) (eX : ∀ H, PEq (X H) (mpMul (mpC a) (X' H)))
    (eY : ∀ H, PEq (Y H) (mpMul (mpC a) (Y' H))) (N : Nat) :
    Cpc G h hh β h0 X Y N = ratR.mul (ratR.mul a a) (Cpc G h hh β h0 X' Y' N) := by
  have e2 : PEq (mpMul (X (h0 + N)) (Y (h0 + N))) (mpMul (mpC (ratR.mul a a)) (mpMul (X' (h0 + N)) (Y' (h0 + N)))) := fun ρ => by
    rw [evP_mul, eX, eY, evP_mul, evP_mul, evP_mul, evP_mul, evP_C, evP_C]
    show ratR.mul (ratR.mul a (evP ρ (X' (h0 + N)))) (ratR.mul a (evP ρ (Y' (h0 + N)))) =
      ratR.mul (ratR.mul a a) (ratR.mul (evP ρ (X' (h0 + N))) (evP ρ (Y' (h0 + N))))
    generalize evP ρ (X' (h0 + N)) = p
    generalize evP ρ (Y' (h0 + N)) = q
    lib_ring
  show ratR.add (Ew G h hh (h0 + N) β N (full (h0 + N)) (mpMul (X (h0 + N)) (Y (h0 + N))))
      (ratR.neg (ratR.mul (Ew G h hh (h0 + N) β N (full (h0 + N)) (X (h0 + N))) (Ew G h hh (h0 + N) β N (full (h0 + N)) (Y (h0 + N))))) =
    ratR.mul (ratR.mul a a) (ratR.add (Ew G h hh (h0 + N) β N (full (h0 + N)) (mpMul (X' (h0 + N)) (Y' (h0 + N))))
      (ratR.neg (ratR.mul (Ew G h hh (h0 + N) β N (full (h0 + N)) (X' (h0 + N))) (Ew G h hh (h0 + N) β N (full (h0 + N)) (Y' (h0 + N))))))
  rw [ew_smul G h hh _ β N _ _ _ _ e2, ew_smul G h hh _ β N _ _ _ _ (eX (h0 + N)), ew_smul G h hh _ β N _ _ _ _ (eY (h0 + N))]
  generalize Ew G h hh (h0 + N) β N (full (h0 + N)) (mpMul (X' (h0 + N)) (Y' (h0 + N))) = p
  generalize Ew G h hh (h0 + N) β N (full (h0 + N)) (X' (h0 + N)) = q
  generalize Ew G h hh (h0 + N) β N (full (h0 + N)) (Y' (h0 + N)) = r
  lib_ring

end

/-- removing a positive factor -/
theorem rnn_unscale (c : Q) (hc : qpos c) (s t : RS) (e : ∀ n, t n = ratR.mul c (s n)) (ht : RNonneg t) : RNonneg s := by
  intro ε hε
  have hcε : qpos (ratR.mul c ε) :=
    ⟨ratPos.nn_mul _ _ hc.1 hε.1, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hc.2 hε.2⟩
  obtain ⟨N, hN⟩ := ht _ hcε
  refine ⟨N, fun n hn => ?_⟩
  have q : ratO.le (ratR.neg (ratR.mul c ε)) (t n) := hN n hn
  rw [e n] at q
  show ratO.le (ratR.neg ε) (s n)
  refine ratO.pos_cancel _ _ c (le0 hc.1) hc.2 ?_
  have e1 : ratR.mul (ratR.neg ε) c = ratR.neg (ratR.mul c ε) := by lib_ring
  rw [e1, ratR.mul_comm (s n) c]
  exact q

/-- **the infinite-volume mass gap at strong coupling for every finite family of local observables** -/
theorem gap_fam1 (u ρ : Q) (hu : qpos u) (hu1 : ratO.le u ratR.one)
    (h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))) (hρ0 : ratO.le ratR.zero ρ)
    (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 → ∀ (G : GG) (h : MP → Q) (hh : HaarOK G h),
      IsGroup G → (∀ f, f ∈ G.all → OnlyX G.N f) → 0 < G.N → 0 < 2 * G.N * G.N →
      ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
        ∃ w m : Nat, ∀ a0 st : Nat,
          RNonneg (rSub (rScale (pwR ratR ρ st)
              (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2))))
            (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G (fun H => famF H fam) (a0 + 2))
              (mir G (fun H => famF H fam) (a0 + 2 + st)))) := by
  obtain ⟨β0, hβ0, H⟩ := gap_fam u ρ hu hu1 h98 hρ0 hρ1 huρ
  refine ⟨β0, hβ0, fun β hβ hββ G h hh hgrp hOX hN hB fam hfam => ?_⟩
  obtain ⟨a, w, m, ha, g⟩ := H β hβ hββ G h hh hgrp hOX hN hB fam hfam
  refine ⟨w, m, fun a0 st => ?_⟩
  refine rnn_unscale (ratR.mul a a) ⟨ratPos.nn_mul _ _ ha.1 ha.1, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF ha.2 ha.2⟩ _ _
    (fun n => ?_) (g a0 st)
  have c1 := cpc_smul G h hh β (w + m + (a0 + 2) + st + 2) a _ _ _ _ (lo_smul G a (fun H => famF H fam) (a0 + 2))
    (mir_smul G a (fun H => famF H fam) (a0 + 2)) n
  have c2 := cpc_smul G h hh β (w + m + (a0 + 2) + st + 2) a _ _ _ _ (lo_smul G a (fun H => famF H fam) (a0 + 2))
    (mir_smul G a (fun H => famF H fam) (a0 + 2 + st)) n
  show ratR.add (ratR.mul (pwR ratR ρ st) (Cpc G h hh β (w + m + (a0 + 2) + st + 2)
      (lo G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2)) (mir G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2)) n))
      (ratR.neg (Cpc G h hh β (w + m + (a0 + 2) + st + 2)
        (lo G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2)) (mir G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2 + st)) n)) =
    ratR.mul (ratR.mul a a) (ratR.add (ratR.mul (pwR ratR ρ st) (Cpc G h hh β (w + m + (a0 + 2) + st + 2)
      (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2)) n))
      (ratR.neg (Cpc G h hh β (w + m + (a0 + 2) + st + 2)
        (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2 + st)) n)))
  rw [c1, c2]
  generalize Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2)) n = p
  generalize Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2 + st)) n = q
  generalize pwR ratR ρ st = r
  lib_ring

end LocLin

#print axioms LocLin.zxE_smul
#print axioms LocLin.ew_smul
#print axioms LocLin.cpc_smul
#print axioms LocLin.rnn_unscale
#print axioms LocLin.gap_fam1
