/-
  ym/KerUni — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 11): the continuity of the kernel in the
  chart, uniformly in the exact sum.
    av_mo    an average of functions which change by at most ε changes by at most ε
    kcu      **KerChart.kc with the same t for all probability weights of the gauge links**
  The grid of ym/MixExp is chosen after t and before the exact sum, so t must not depend on the sum.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.KerChart

namespace KerUni

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open TwistGap (H4 qm qc qn)
open SheetSum (qo)
open SliceGp (Un Cf unG cfG vl vl_un ax)
open TrunStep (Mx Ve)
open SU2Char (cN)
open CubeMono (I I_mo I_ad I_c)
open LinkInv (wn ln)
open GaugeAct (ga ul)
open FlatLoss (join)
open GridUn LinkCont KerCont
open PowMod (Mo)
open MixGrid (Dx)
open RadMom (ab)
open BoxKer (cu)
open SliceTree (Pb)
open FlatChart (hc ch x1 bt)

open KerChart

theorem av_mo {X J : Type} (D : X → X → Prop) (u : J → Q) (lu : List J) (u0 : ∀ j, ratO.le ratR.zero (u j)) (u1 : I ratR u lu (fun _ => ratR.one) = ratR.one)
    (ε : Q) (F : J → X → Q) (h : ∀ j, Mo D ε (F j)) : Mo D ε (fun x => I ratR u lu (fun j => F j x)) := fun x y d => by
  have a := I_mo ratR ratO u lu u0 _ _ (fun j => h j x y d)
  rw [I_ad, NaProd.I_k u lu ε, u1] at a
  have o : ratR.mul ε ratR.one = ε := by lib_ring
  rw [o] at a
  exact a

section
variable (q m v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat)

/-- the parameters: the other point and the gauge transformation -/
abbrev Pr (m v : Nat) : Type := (Cf ratR 3 × Cf ratR (m + m)) × Cf ratR v

def fA (i : Cf ratR 3 × Pr m v) (y : Cf ratR (m + m)) : Q :=
  ratR.mul (invQ (K0 a b L P N)) (Ve (m + m + 3 + m) a b L P N (emb q m (i.1, y)) (ga v (m + m + 3 + m) s t i.2.2 (emb q m i.2.1)))
def fB (i : Cf ratR 3 × Pr m v) (y : Cf ratR (m + m)) : Q :=
  ratR.mul (invQ (K0 a b L P N)) (Ve (m + m + 3 + m) a b L P N (emb q m i.2.1) (ga v (m + m + 3 + m) s t i.2.2 (emb q m (i.1, y))))
def fC (ρ : Q) (M M' : Nat) (i : Cf ratR 3 × Pr m v) (y : Cf ratR (m + m)) : Q := PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m (i.1, y))

theorem uA : Uc (fA q m v s t a b L P N) :=
  uc_mu _ _ (uc_c (invQ (K0 a b L P N))) (uc_ve' (m + m + 3 + m) a b L P (fun (i : Cf ratR 3 × Pr m v) y => emb q m (i.1, y)) (ul_emb q m (fun i : Cf ratR 3 × Pr m v => i.1)) N
    (fun i => ga v (m + m + 3 + m) s t i.2.2 (emb q m i.2.1)))

theorem uB : Uc (fB q m v s t a b L P N) := by
  have sy : ∀ x y : Cf ratR (m + m + 3 + m), Ve (m + m + 3 + m) a b L P N x y = Ve (m + m + 3 + m) a b L P N y x := fun x y => by rw [TruncGo.ve_e, TruncGo.ve_e, GaugeAct.ax_cm]
  exact uc_mu _ _ (uc_c (invQ (K0 a b L P N)))
    (uc_cg (fun (i : Cf ratR 3 × Pr m v) y => Ve (m + m + 3 + m) a b L P N (ga v (m + m + 3 + m) s t i.2.2 (emb q m (i.1, y))) (emb q m i.2.1)) _
      (fun i y => sy (emb q m i.2.1) (ga v (m + m + 3 + m) s t i.2.2 (emb q m (i.1, y))))
      (uc_ve' (m + m + 3 + m) a b L P (fun (i : Cf ratR 3 × Pr m v) y => ga v (m + m + 3 + m) s t i.2.2 (emb q m (i.1, y)))
        (ul_ga v (fun i : Cf ratR 3 × Pr m v => i.2.2) (m + m + 3 + m) s t (fun i y => emb q m (i.1, y)) (ul_emb q m (fun i : Cf ratR 3 × Pr m v => i.1))) N (fun i => emb q m i.2.1)))

theorem uC (ρ : Q) (M M' : Nat) : Uc (fC q m v P ρ M M') :=
  uc_gq' (m + m + 3 + m) P (fun (i : Cf ratR 3 × Pr m v) y => emb q m (i.1, y)) (ul_emb q m (fun i : Cf ratR 3 × Pr m v => i.1)) ρ M M'

/-- **the continuity, uniformly in the sum over the gauge links** -/
theorem kcu (ρ : Q) (M M' : Nat) (ε : Q) (e0 : Pos ratR ratO ε) : ∃ θ, ratO.le ratR.zero θ ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg θ)) ∧
    Mo (Dx (Cf ratR 3) θ (m + m)) ε (fun z => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m z)) ∧
    ∀ (w1 : Un ratR → Q) (l1 : List (Un ratR)), (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ z', Mo (Dx (Cf ratR 3) θ (m + m)) ε (fun z => Kc q m v s t a b L P N w1 l1 z z')) ∧ (∀ z, Mo (Dx (Cf ratR 3) θ (m + m)) ε (Kc q m v s t a b L P N w1 l1 z)) := by
  obtain ⟨θ1, t0, t1, h⟩ := two _ _ ε ε ((uA q m v s t a b L P N).mo ε e0) ((uB q m v s t a b L P N).mo ε e0)
  obtain ⟨θ2, t0', t1', h'⟩ := (uC q m v P ρ M M').mo ε e0
  have fin : ∀ τ, ratO.le θ1 τ → ratO.le θ2 τ → Mo (Dx (Cf ratR 3) τ (m + m)) ε (fun z => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m z)) ∧
      ∀ (w1 : Un ratR → Q) (l1 : List (Un ratR)), (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
        (∀ z', Mo (Dx (Cf ratR 3) τ (m + m)) ε (fun z => Kc q m v s t a b L P N w1 l1 z z')) ∧ (∀ z, Mo (Dx (Cf ratR 3) τ (m + m)) ε (Kc q m v s t a b L P N w1 l1 z)) := fun τ l l' => by
    refine ⟨mo_p (fC q m v P ρ M M') (fun _ z => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m z)) (fun _ _ => rfl) τ ε (fun i x y d => h' i x y (dn_mo _ _ l' _ x y d))
      ((((cfG ratR 3).on, (cfG ratR (m + m)).on), (cfG ratR v).on) : Pr m v), fun w1 l1 w0 I1 => ?_⟩
    obtain ⟨h0, h1⟩ := NaProd.un_n w1 l1 v w0 I1
    constructor
    · intro z' p r d
      have k := av_mo (Dx (Cf ratR 3) τ (m + m)) (wn w1 v) (ln l1 v) h0 h1 ε
        (fun g z => ratR.mul (invQ (K0 a b L P N)) (Ve (m + m + 3 + m) a b L P N (emb q m z) (ga v (m + m + 3 + m) s t g (emb q m z'))))
        (fun g => mo_p (fA q m v s t a b L P N) (fun (i : Pr m v) z => ratR.mul (invQ (K0 a b L P N)) (Ve (m + m + 3 + m) a b L P N (emb q m z) (ga v (m + m + 3 + m) s t i.2 (emb q m i.1))))
          (fun _ _ => rfl) τ ε (fun i x y d => (h i x y (dn_mo _ _ l _ x y d)).1) ((z', g) : Pr m v)) p r d
      show ratO.le (Kc q m v s t a b L P N w1 l1 r z') (ratR.add (Kc q m v s t a b L P N w1 l1 p z') ε)
      unfold Kc
      rw [← I_c, ← I_c]
      exact k
    · intro z p r d
      have k := av_mo (Dx (Cf ratR 3) τ (m + m)) (wn w1 v) (ln l1 v) h0 h1 ε
        (fun g z' => ratR.mul (invQ (K0 a b L P N)) (Ve (m + m + 3 + m) a b L P N (emb q m z) (ga v (m + m + 3 + m) s t g (emb q m z'))))
        (fun g => mo_p (fB q m v s t a b L P N) (fun (i : Pr m v) z' => ratR.mul (invQ (K0 a b L P N)) (Ve (m + m + 3 + m) a b L P N (emb q m i.1) (ga v (m + m + 3 + m) s t i.2 (emb q m z'))))
          (fun _ _ => rfl) τ ε (fun i x y d => (h i x y (dn_mo _ _ l _ x y d)).2) ((z, g) : Pr m v)) p r d
      show ratO.le (Kc q m v s t a b L P N w1 l1 z r) (ratR.add (Kc q m v s t a b L P N w1 l1 z p) ε)
      unfold Kc
      rw [← I_c, ← I_c]
      exact k
  cases ratO.le_total θ1 θ2 with
  | inl l => exact ⟨θ2, t0', t1', fin θ2 l (ratO.le_refl _)⟩
  | inr l => exact ⟨θ1, t0, t1, fin θ1 (ratO.le_refl _) l⟩
end

end KerUni
#print axioms KerUni.av_mo
#print axioms KerUni.uA
#print axioms KerUni.uB
#print axioms KerUni.uC
#print axioms KerUni.kcu
