/-
  ym/TrFlux — T45, CL1-b3, step 4b, route 3, step 3-4: the two traces of ym/BoxKer against the two partition functions of the coupling.
    kq_plain, step_ve   a product of steps without signs is a power of the kernel; a step with signs is the kernel Uk
    tr_plain, tr_flux   the traces of ym/BoxIter are the traces TrB of ym/TrBox without signs and with the signs ef at the time 0
    sg_one, sg_two      the signs of the box are those of the planes (1, 2) and (1, 2), (0, 3) of ym/TwistBox
    den_box, num_box    **at the coupling β = 2 g and the box 2^k, 2^k, 2^k, 2^(k+1) the normalised traces without and with the flux and the
                        denominator and the numerator of ym/TwistRat.ratS differ by at most δ**, for every δ > 0 and all large orders
  Lean 4 core only, no axioms.
-/
import ym.TrBox
import ym.BoxIter
import ym.TwistRat

namespace TrFlux

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceTwist LatKer BoxKer StepAct Unroll TrunProd TrBox
open TwistBox (St inc rg fm mem_fm pls sg co TZ)
open LinkSign (sgB)
open RadMom (ab)
open ExpRat (cfQ)
open GBox (InS nG Act ZG Lg stG stG_in all6 zg_box)

def no : Nat → Bool := fun _ => false

/-! ## the kernels -/

theorem kq_plain (M S : Nat) (F : Nat → MP) (V : MP) : ∀ n, (∀ k, k ≤ n → VE S (iL M (F k)) V) → VE S (kq M S F n) (kp S V n)
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => cmp_ext S _ _ _ _ (h (n + 1) (Nat.le_refl _)) (kq_plain M S F V n (fun k hk => h k (Nat.le_succ_of_le hk)))

theorem step_ve (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) (e : Nat → Bool) (he : Su S e) :
    VE S (iL M (Fe M S N g Ps Ts e)) (Uk S e (ker M S N g Ps Ts)) := fun x y hx hy _ uy => by
  obtain ⟨y', _, _, r⟩ := ex_R S e he y hy uy
  rw [uk_val S e _ x y y' hx r]
  refine iL_ext M _ _ _ _ (fun t ht _ => ?_)
  show evC SU2.N (Fe M S N g Ps Ts e) (t ++ (x ++ (y ++ []))) = evC SU2.N (Fk M S N g Ps Ts) (t ++ (x ++ (y' ++ [])))
  rw [apnil, apnil]
  exact fe_move M S N g Ps Ts e t x y y' ht hx r

theorem uk_no (S : Nat) (V : MP) : VE S (Uk S no V) V := fun x y _ _ _ _ =>
  fs_none (e2 S no) (fun d => by
    unfold e2 no
    cases Nat.blt d S <;> rfl) V _

theorem step_no (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) : VE S (iL M (Fe M S N g Ps Ts no)) (ker M S N g Ps Ts) := fun x y hx hy ux uy =>
  (step_ve M S N g Ps Ts no (fun _ _ => rfl) x y hx hy ux uy).trans (uk_no S _ x y hx hy ux uy)

/-! ## the traces -/

section
variable (L : Tr) (n N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the signs of the flux: ef at the time 0 -/
def e0 (L : Tr) (j : Nat) : Nat → Bool := cond (Nat.beq j 0) (ef L) no

theorem tr_plain : TrB L n N g σ (fun _ => no) = tr (L.1 * L.2.1 * L.2.2 * 3) (kp (L.1 * L.2.1 * L.2.2 * 3) (kerB L N g σ) n) :=
  tr_ext _ _ _ (kq_plain (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ _ n (fun _ _ => step_no _ _ N g _ _))

theorem tr_flux : TrB L (n + 1) N g σ (e0 L) = tr (L.1 * L.2.1 * L.2.2 * 3) (cmp (L.1 * L.2.1 * L.2.2 * 3) (Uk (L.1 * L.2.1 * L.2.2 * 3) (ef L) (kerB L N g σ)) (kp (L.1 * L.2.1 * L.2.2 * 3) (kerB L N g σ) n)) := by
  refine tr_ext _ _ _ (cmp_ext _ _ _ _ _ ?_ (kq_plain (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ _ n (fun k hk => ?_)))
  · show VE _ (iL (L.1 * L.2.1 * L.2.2) (Fe _ _ N g (Ps L σ) (Ts L) (e0 L (n + 1 - (n + 1))))) _
    rw [sub_of (n + 1) (n + 1) 0 rfl]
    exact step_ve _ _ N g _ _ (ef L) (ef_su L)
  · obtain ⟨e, he⟩ := LibNatSub.le_ex hk
    show VE _ (iL (L.1 * L.2.1 * L.2.2) (Fe _ _ N g (Ps L σ) (Ts L) (e0 L (n + 1 - k)))) _
    rw [sub_of (n + 1) k (e + 1) (by
      rw [he]
      rfl)]
    exact step_no _ _ N g _ _

theorem no_su (S : Nat) : Su S no := fun _ _ => rfl

theorem no_flat (l : List Pq) : Flat no l := fun _ _ => by
  show ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ratR.one = ratR.one
  lib_ring

theorem e0_su (j : Nat) : Su (L.1 * L.2.1 * L.2.2 * 3) (e0 L j) := by
  unfold e0
  cases Nat.beq j 0 with
  | true => exact ef_su L
  | false => exact no_su _

theorem e0_flat (j : Nat) : Flat (e0 L j) (Ps L σ) := by
  unfold e0
  cases Nat.beq j 0 with
  | true => exact ef_flat L σ
  | false => exact no_flat _

end

/-! ## the signs of the box -/

theorem fm_ext {A B : Type} (f h : A → List B) : ∀ l : List A, (∀ a, a ∈ l → f a = h a) → fm f l = fm h l
  | [], _ => rfl
  | a :: l, k => by
    show f a ++ fm f l = h a ++ fm h l
    rw [k a (List.Mem.head _), fm_ext f h l (fun b hb => k b (List.Mem.tail _ hb))]

theorem zg_ext (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (β : Q) (N : Nat) : ZG s σ β N = ZG s τ β N := by
  have e : Lg s σ = Lg s τ := fm_ext _ _ _ (fun z hz => fm_ext _ _ _ (fun p hp => by rw [h z (stG_in s z hz) p hp]))
  unfold ZG
  rw [e]

/-- the signs of the flux through the plane (1, 2) on a slice -/
def s12 (z : Tr) (p : Nat × Nat) : Q := sg [(1, 2)] (z4 z 0) p

theorem s12_ab (z : Tr) (p : Nat × Nat) : ab ratR ratO (s12 z p) ratR.one := by
  show ab ratR ratO (cond _ (ratR.neg ratR.one) ratR.one) ratR.one
  generalize (TwistBox.inF p [(1, 2)] && (Nat.beq (co (z4 z 0) p.1) 0 && Nat.beq (co (z4 z 0) p.2) 0)) = b
  cases b
  · exact ab_self _ one_nn
  · exact ab_neg _ _ (ab_self _ one_nn)

theorem sg_one (L : Tr) (n : Nat) (z : St) (_ : InS (bx L n) z) : ∀ p, p ∈ pls → sg4 L s12 (fun _ => no) z p = sg [(1, 2)] z p :=
  all6 (fun p => sg4 L s12 (fun _ => no) z p = sg [(1, 2)] z p) rfl rfl rfl rfl rfl rfl

theorem sg_two (L : Tr) (n : Nat) (z : St) (h : InS (bx L n) z) : ∀ p, p ∈ pls → sg4 L s12 (e0 L) z p = sg [(1, 2), (0, 3)] z p := by
  have hi : In L (z.1, z.2.1, z.2.2.1) := ⟨h.1, h.2.1, h.2.2.1⟩
  refine all6 (fun p => sg4 L s12 (e0 L) z p = sg [(1, 2), (0, 3)] z p) rfl rfl ?_ rfl ?_ ?_
  · show sgB (e0 L z.2.2.2 (li L (z.1, z.2.1, z.2.2.1) 0)) = cond (true && (Nat.beq z.1 0 && Nat.beq z.2.2.2 0)) (ratR.neg ratR.one) ratR.one
    unfold e0
    cases Nat.beq z.2.2.2 0 with
    | true =>
      show sgB (ef L (li L (z.1, z.2.1, z.2.2.1) 0)) = _
      rw [ef_val L _ 0 hi (by decide)]
      show sgB (true && Nat.beq z.1 0) = _
      cases Nat.beq z.1 0 <;> rfl
    | false =>
      show ratR.one = _
      cases Nat.beq z.1 0 <;> rfl
  · show sgB (e0 L z.2.2.2 (li L (z.1, z.2.1, z.2.2.1) 1)) = ratR.one
    unfold e0
    cases Nat.beq z.2.2.2 0 with
    | true =>
      show sgB (ef L (li L (z.1, z.2.1, z.2.2.1) 1)) = _
      rw [ef_val L _ 1 hi (by decide)]
      rfl
    | false => rfl
  · show sgB (e0 L z.2.2.2 (li L (z.1, z.2.1, z.2.2.1) 2)) = ratR.one
    unfold e0
    cases Nat.beq z.2.2.2 0 with
    | true =>
      show sgB (ef L (li L (z.1, z.2.1, z.2.2.1) 2)) = _
      rw [ef_val L _ 2 hi (by decide)]
      rfl
    | false => rfl

/-! ## the box of the coupling -/

/-- |a − b| ≤ δ -/
def Cl (a b δ : Q) : Prop := ratO.le a (ratR.add b δ) ∧ ratO.le b (ratR.add a δ)

section
variable (k n : Nat) (hn : n + 1 = 2 ^ (k + 1)) (g : Q) (hg : ratO.le ratR.zero g) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero)

theorem box_eq (hn : n + 1 = 2 ^ (k + 1)) (F : List (Nat × Nat)) (β : Q) (N : Nat) : ZG (bx (cu (2 ^ k)) n) (sg F) β N = TZ SU2 haarSU2 HaarOKSU2.haar_ok F k β N := by
  rw [← zg_box F k β N, ← hn]

include hn hg hδ hδ0 in
/-- **the denominator**: the trace of n + 1 steps without the flux -/
theorem den_box : ∃ N0, ∀ i, Cl
    (ratR.mul (TimeLay.pr (fun _ => cfQ (N0 + i)) (n + 1)) (tr (2 ^ k * 2 ^ k * 2 ^ k * 3) (kp (2 ^ k * 2 ^ k * 2 ^ k * 3) (kerB (cu (2 ^ k)) (N0 + i) g s12) n)))
    (ratR.mul (cfQ (N0 + i)) (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k (ratR.mul g (ratR.add ratR.one ratR.one)) (N0 + i))) δ := by
  obtain ⟨N0, h⟩ := tr_box (cu (2 ^ k)) n g hg s12 s12_ab (fun _ => no) (fun _ => no_su _) (fun _ => no_flat _) δ hδ hδ0
  refine ⟨N0, fun i => ?_⟩
  have a := h i
  rw [tr_plain, zg_ext _ _ _ (sg_one (cu (2 ^ k)) n), box_eq k n hn] at a
  exact a

end

/-- **the numerator**: the trace of n + 2 steps, one of them with the flux through the plane (0, 3) -/
theorem num_box (k n : Nat) (hn : n + 1 + 1 = 2 ^ (k + 1)) (g : Q) (hg : ratO.le ratR.zero g) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) : ∃ N0, ∀ i, Cl
    (ratR.mul (TimeLay.pr (fun _ => cfQ (N0 + i)) (n + 1 + 1)) (tr (2 ^ k * 2 ^ k * 2 ^ k * 3)
      (cmp (2 ^ k * 2 ^ k * 2 ^ k * 3) (Uk (2 ^ k * 2 ^ k * 2 ^ k * 3) (ef (cu (2 ^ k))) (kerB (cu (2 ^ k)) (N0 + i) g s12)) (kp (2 ^ k * 2 ^ k * 2 ^ k * 3) (kerB (cu (2 ^ k)) (N0 + i) g s12) n))))
    (ratR.mul (cfQ (N0 + i)) (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2), (0, 3)] k (ratR.mul g (ratR.add ratR.one ratR.one)) (N0 + i))) δ := by
  obtain ⟨N0, h⟩ := tr_box (cu (2 ^ k)) (n + 1) g hg s12 s12_ab (e0 (cu (2 ^ k))) (e0_su (cu (2 ^ k))) (e0_flat (cu (2 ^ k)) s12) δ hδ hδ0
  refine ⟨N0, fun i => ?_⟩
  have a := h i
  rw [tr_flux, zg_ext _ _ _ (sg_two (cu (2 ^ k)) (n + 1)), box_eq k (n + 1) hn] at a
  exact a

end TrFlux

#print axioms TrFlux.step_ve
#print axioms TrFlux.tr_plain
#print axioms TrFlux.tr_flux
#print axioms TrFlux.sg_two
#print axioms TrFlux.den_box
#print axioms TrFlux.num_box
