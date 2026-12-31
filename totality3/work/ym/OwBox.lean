/-
  ym/OwBox — T45, CL1-b3 (Band0, region of BandP, step 47m-12v): the exchange of the first points for all points of a cell of the box.
  The theorem of ym/BoxEx compares two points with the same time links.  The energy of a step does not depend on the time links of its first point, so these can be
  replaced by 1, and a cell is a set of slices.
    pw_1     the powers do not depend on the time links of the first point if the kernel does not
    fk_1     the cut exponential of the energy does not
    cell     the inequality of one cell near a base, from the inequality over the base for the kernel cut at a distance from the base
    ow       **OneWay.Ow for a cover by cells which are cut or near a good base**
  Lean 4 core only, no axioms.
-/
import ym.BoxEx
import ym.CutOw
import ym.BlockMove

namespace OwBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open PlaqMove (Nb)
open SliceGp (Cf vl cfG)
open EnBase (Cp)
open GaugeNear (di)
open LocKern (Vb)
open StepCut (te Hh Rh)
open BoxEx (Lat fk)
open TreeKer (pe)
open SU2Char (cN)

variable (nl m : Nat)

/-- **the time links of the first point** -/
theorem pw_1 (w : Cp nl m → Q) (ls : List (Cp nl m)) (V : Cp nl m → Cp nl m → Q) (hV : ∀ h h' x z, V (h, x) z = V (h', x) z) : ∀ N h h' x z, pow ratR w V ls N (h, x) z = pow ratR w V ls N (h', x) z
  | 0, h, h', x, z => hV h h' x z
  | N + 1, h, h', x, z => by
    show I ratR w ls (fun u => ratR.mul (V (h, x) u) (pow ratR w V ls N u z)) = I ratR w ls (fun u => ratR.mul (V (h', x) u) (pow ratR w V ls N u z))
    exact I_cg ratR w ls _ _ (fun u => congrArg (fun q => ratR.mul q (pow ratR w V ls N u z)) (hV h h' x u))

variable (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D Ma : Q) (Kt : Nat)

theorem fk_1 (h h' : Cf ratR m) (x : Cf ratR nl) (z : Cp nl m) : fk nl m a b n s t L P D Ma Kt (h, x) z = fk nl m a b n s t L P D Ma Kt (h', x) z := rfl

/-- the slices within c of the base -/
def Nx (B : Cf ratR nl) (c : Q) (x : Cf ratR nl) : Prop := ∀ i, i < nl → Nb ratR ratO (di ratR (vl ratR nl x i) (vl ratR nl B i)) c

/-- **the inequality over a base**, for two first points with the time links 1 -/
def Hb (w : Cp nl m → Q) (ls : List (Cp nl m)) (V2 : Cp nl m → Cp nl m → Q) (N : Nat) (β' c0 ρ0 : Q) (B : Cf ratR nl) : Prop :=
  ∀ y o : Cp nl m, o.1 = y.1 → (∀ v, v < m → Nb ratR ratO (di ratR (vl ratR m y.1 v) (qo ratR)) β') → Nx nl B c0 y.2 → Nx nl B c0 o.2 → ∀ z z0,
    (pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N y z = ratR.zero ∨ pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N o z0 = ratR.zero) ∨
      ratO.le (ratR.mul (pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N y z) (pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N o z0))
        (ratR.mul ρ0 (ratR.mul (pow ratR w V2 ls N o z) (pow ratR w V2 ls N y z0)))

variable (Z : Lat nl m a b n s t L) (an : a ≠ ratR.zero) (nn : n ≠ ratR.zero)
  (r σ : Q) (r0 : ratO.le ratR.zero r) (σ0 : ratO.le ratR.zero σ) (hr : ratO.le D (ratR.mul a (ratR.mul r r))) (hσ : ratO.le (ratR.add D D) (ratR.mul n (ratR.mul σ σ)))
  (β' c0 ρ0 : Q) (β0 : ratO.le ratR.zero β') (N M : Nat) (hN : N < M) (hc : ratO.le (Hh m r σ) β') (hM : ratO.le (ratR.add c0 (ratR.mul (cN ratR M) (Rh m r σ))) β')
  (w : Cp nl m → Q) (ls : List (Cp nl m)) (V2 : Cp nl m → Cp nl m → Q) (hV2 : ∀ h h' x z, V2 (h, x) z = V2 (h', x) z)

include Z an nn r0 σ0 hr hσ β0 hN hc hM hV2 in
/-- **one cell near a base** -/
theorem cell (B : Cf ratR nl) (HB : Hb nl m a b n s t L P D Ma Kt w ls V2 N β' c0 ρ0 B) (y y' : Cp nl m) (hy : Nx nl B c0 y.2) (hy' : Nx nl B c0 y'.2) (z u : Cp nl m) :
    (pow ratR w (fk nl m a b n s t L P D Ma Kt) ls N y z = ratR.zero ∨ pow ratR w (fk nl m a b n s t L P D Ma Kt) ls N y' u = ratR.zero) ∨
      ratO.le (ratR.mul (pow ratR w (fk nl m a b n s t L P D Ma Kt) ls N y z) (pow ratR w (fk nl m a b n s t L P D Ma Kt) ls N y' u))
        (ratR.mul ρ0 (ratR.mul (pow ratR w V2 ls N y' z) (pow ratR w V2 ls N y u))) := by
  obtain ⟨h, x⟩ := y
  obtain ⟨h', x'⟩ := y'
  have o : ∀ v, v < m → Nb ratR ratO (di ratR (vl ratR m (cfG ratR m).on v) (qo ratR)) β' := fun v _ => by
    rw [BlockMove.vl_on]
    exact GaugeNear.di_0 ratR ratO _ _ β0
  have k : ∀ q : Cf ratR nl, Nx nl B c0 q → StepCut.Pk nl m r σ B β' c0 0 ((cfG ratR m).on, q) := fun q hq => ⟨o, fun l hl => by
    have e : ratR.add c0 (ratR.mul (cN ratR 0) (Rh m r σ)) = c0 := by
      show ratR.add c0 (ratR.mul ratR.zero (Rh m r σ)) = c0
      generalize Rh m r σ = g
      lib_ring
    rw [e]
    exact hq l hl⟩
  have lc := fun (q : Cf ratR nl) (hq : Nx nl B c0 q) (v : Cp nl m) =>
    StepCut.loc nl m a b n s t L P D Z.a0 an Z.b0 Z.n0 nn Z.hs Z.ht Z.hL Z.cL Z.hm r σ r0 σ0 hr hσ
      (fun x y => ExpGain.ex Kt (ratR.add Ma (ratR.neg (EnBase.E0 nl m a b n s t L P (KerPt.tl m (fun i => i)) x y)))) B β' c0 M hc hM w ls N hN ((cfG ratR m).on, q) v (k q hq)
  have g := HB ((cfG ratR m).on, x) ((cfG ratR m).on, x') rfl o hy hy' z u
  have f1 := fk_1 nl m a b n s t L P D Ma Kt
  rw [pw_1 nl m w ls _ f1 N h (cfG ratR m).on x z, pw_1 nl m w ls _ f1 N h' (cfG ratR m).on x' u, pw_1 nl m w ls V2 hV2 N h' (cfG ratR m).on x' z, pw_1 nl m w ls V2 hV2 N h (cfG ratR m).on x u]
  have e1 : pow ratR w (fk nl m a b n s t L P D Ma Kt) ls N ((cfG ratR m).on, x) z = pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N ((cfG ratR m).on, x) z := lc x hy z
  have e2 : pow ratR w (fk nl m a b n s t L P D Ma Kt) ls N ((cfG ratR m).on, x') u = pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N ((cfG ratR m).on, x') u := lc x' hy' u
  rw [e1, e2]
  exact g

include Z an nn r0 σ0 hr hσ β0 hN hc hM hV2 in
/-- **the exchange in the cells of the box** -/
theorem ow (w0 : ∀ z, ratO.le ratR.zero (w z)) (U : Cp nl m → Cp nl m → Q) (θ : Q) (θ0 : ratO.le ratR.zero θ) (ρ00 : ratO.le ratR.zero ρ0) (U0 : ∀ x y, ratO.le ratR.zero (U x y))
    (f0 : ∀ x y, ratO.le ratR.zero (fk nl m a b n s t L P D Ma Kt x y)) (V20 : ∀ x y, ratO.le ratR.zero (V2 x y))
    (hU : ∀ x y, ratO.le (U x y) (ratR.mul θ (fk nl m a b n s t L P D Ma Kt x y))) (C : List (List (Cp nl m)))
    (hC : ∀ c, c ∈ C → (∀ y, y ∈ c → ∀ z, U y z = ratR.zero) ∨ ∃ B, Hb nl m a b n s t L P D Ma Kt w ls V2 N β' c0 ρ0 B ∧ ∀ y, y ∈ c → Nx nl B c0 y.2) :
    OneWay.Ow ratR ratO C (pow ratR w U ls N) (pow ratR w V2 ls N) (ratR.mul (ratR.mul (pe ratR θ (N + 1)) (pe ratR θ (N + 1))) ρ0) := by
  refine CutOw.ow ratR ratO w ls (GaussPos.one_nn ratR ratO) w0 U (fk nl m a b n s t L P D Ma Kt) V2 θ ρ0 θ0 ρ00 U0 f0 V20 hU N C (fun c hc' => ?_)
  cases hC c hc' with
  | inl g => exact Or.inl g
  | inr g =>
    obtain ⟨B, HB, g⟩ := g
    exact Or.inr (fun y hy y' hy' z u => cell nl m a b n s t L P D Ma Kt Z an nn r σ r0 σ0 hr hσ β' c0 ρ0 β0 N M hN hc hM w ls V2 hV2 B HB y y' (g y hy) (g y' hy') z u)

end OwBox
#print axioms OwBox.pw_1
#print axioms OwBox.fk_1
#print axioms OwBox.cell
#print axioms OwBox.ow
