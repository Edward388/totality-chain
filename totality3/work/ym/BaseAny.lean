/-
  ym/BaseAny — T45, CL1-b3 (Band0, region of BandP, step 47m-15df): **one base for every configuration of small action, near the center or away from it**.
  Two cases for the four holonomies H: one of them has a vector part of size at least ρ, then ym/TorBase gives the axis; or all of them are within ρ of the center, then any axis serves.
    any      a rotation U so that U H_d U* is within Bd ρ h of the torus for the four directions, in both cases
    four     the four points of the torus as v4
    axis     U = (0, (a c, b c, c)), the form of ym/BoxTurn
    dfd      the defect of a b* is the squared distance of a and b
    base     **a configuration Z with links 1 on the tree and action at most s has a base (v, U) so that every configuration Y near some Z' of this kind with holonomies near
             those of Z is within σ of 1, seen from the turned base**
  The distance is Bd ρ h, so ρ is to be small, a power of 1 / log β over the volume; the holonomies which nearly commute need the action small against ρ².
  The grid sum is not treated here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxSee
import ym.TorBase

namespace BaseAny

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open TorCurl (tt n2)
open FreeLnk (Bx Tz)
open GaugeNear (di)
open CurlMove (m1)
open PlaqMove (Nb)
open AxisTurn (au)
open AxisNear (ps cm)
open TorBase (Bd)
open BoxTurn (yt Ad)
open BoxHol (cl v4 Ho Rg)
open SU2Char (cN)

/-! ## the axis -/

/-- one holonomy is away from the center, or none is -/
theorem far (H : Nat → H4 Q) (ρ : Q) : ∀ n, (∃ m, ratO.le ρ (nr ratR (H m).v)) ∨ ∀ m, m < n → ratO.le (nr ratR (H m).v) ρ
  | 0 => Or.inr (fun m h => absurd h (Nat.not_lt_zero m))
  | n + 1 => by
    cases ratO.le_total ρ (nr ratR (H n).v) with
    | inl h => exact Or.inl ⟨n, h⟩
    | inr h =>
      cases far H ρ n with
      | inl k => exact Or.inl k
      | inr k =>
        refine Or.inr (fun m hm => ?_)
        cases Nat.lt_or_ge m n with
        | inl q => exact k m q
        | inr q =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hm) q]
          exact h

theorem ps_le (b : H4 Q) : ratO.le (ps ratR b) (nr ratR b.v) := by
  refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO b.v.z) ?_
  unfold ps
  dsimp only [nr, TwistGap.dot]
  lib_ring

/-- **one rotation in both cases** -/
theorem any (H : Nat → H4 Q) (hH : ∀ μ, qn ratR (H μ) = ratR.one) (k ρ h : Q) (hk : ∀ μ ν, ratO.le (cm ratR (H μ) (H ν)) k)
    (hh : Pos ratR ratO h) (hg : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul h h)))) (p1 : ratO.le (ratR.add ρ ρ) ratR.one)
    (hp : ratO.le (ratR.add k (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul h h))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul h h))) ρ))) :
    ∃ (U : H4 Q) (i : Q), ratR.mul i (qn ratR U) = ratR.one ∧ U.w = ratR.zero ∧ U.v.z ≠ ratR.zero ∧
      ∀ μ, μ < 4 → ∃ v : Q × Q, n2 ratR v = ratR.one ∧ ratO.le (qn ratR (di ratR (au ratR U i (H μ)) (tt ratR v))) (Bd ρ h) := by
  cases far H ρ 4 with
  | inl e =>
    obtain ⟨m, hm⟩ := e
    obtain ⟨U, i, a1, a2, a3, a4⟩ := TorBase.base H hH m k ρ ρ h (hk m) hm hh hg p1 hp
    exact ⟨U, i, a1, a2, a3, fun μ _ => a4 μ⟩
  | inr e =>
    have hi : ratR.mul ratR.one (qn ratR (⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.one⟩⟩ : H4 Q)) = ratR.one := by
      dsimp only [qn, nr, TwistGap.dot]
      lib_ring
    refine ⟨⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.one⟩⟩, ratR.one, hi, rfl, HaarGenS.one_ne, fun μ hμ => ?_⟩
    refine TorBase.near _ ((AxisTurn.au_n ratR _ _ hi _).trans (hH μ)) ρ h ?_ p1 hh
    refine ratO.le_trans _ _ _ (ps_le _) ?_
    rw [TorBase.au_v _ _ hi]
    exact e μ hμ

/-- the four points of the torus -/
theorem four (P : Nat → Q × Q → Prop) (h : ∀ μ, μ < 4 → ∃ v : Q × Q, n2 ratR v = ratR.one ∧ P μ v) :
    ∃ v0 v1 v2 v3 : Q × Q, n2 ratR v0 = ratR.one ∧ n2 ratR v1 = ratR.one ∧ n2 ratR v2 = ratR.one ∧ n2 ratR v3 = ratR.one ∧ ∀ d, d < 4 → P d (v4 v0 v1 v2 v3 d) := by
  obtain ⟨v0, a0, b0⟩ := h 0 (by decide)
  obtain ⟨v1, a1, b1⟩ := h 1 (by decide)
  obtain ⟨v2, a2, b2⟩ := h 2 (by decide)
  obtain ⟨v3, a3, b3⟩ := h 3 (by decide)
  refine ⟨v0, v1, v2, v3, a0, a1, a2, a3, fun d hd => ?_⟩
  match d with
  | 0 => exact b0
  | 1 => exact b1
  | 2 => exact b2
  | 3 => exact b3
  | d + 4 => exact absurd hd (Nat.not_lt_of_le (Nat.le_add_left 4 d))

/-- the form of the axis -/
theorem axis (U : H4 Q) (h : U.w = ratR.zero) (hz : U.v.z ≠ ratR.zero) : ∃ a b c : Q, U = ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ := by
  cases U with | mk w v =>
  cases v with | mk x y z =>
  have hw : w = ratR.zero := h
  have i : ratR.mul z (invQ z) = ratR.one := mul_invQ z hz
  have e : ∀ x : Q, ratR.mul (ratR.mul x (invQ z)) z = x := fun x => by
    refine Eq.trans (b := ratR.mul x (ratR.mul z (invQ z))) ?_ ?_
    · generalize invQ z = q
      lib_ring
    · rw [i]
      lib_ring
  refine ⟨ratR.mul x (invQ z), ratR.mul y (invQ z), z, ?_⟩
  rw [e, e, hw]

/-! ## the base -/

theorem dfd (a b : H4 Q) (hb : qn ratR b = ratR.one) : SheetSum.df ratR (qm ratR a (qc ratR b)) = qn ratR (di ratR a b) :=
  AxisNear.df_d ratR a b hb

section
variable {i j : Nat} (T : Trs i j) (N M : Nat) (q : HalfOb.Pt i → Nat) (p : HalfOb.Pt j → Nat) (hq : Rg i N q) (hp : Rg j M p) (L : Nat) (hN : N + 1 ≤ L) (hM : M + 1 ≤ L)

/-- links of length 1, equal to 1 on the tree, and action at most s -/
structure Sm (s : Q) (Z : Nat × Bx i j → H4 Q) : Prop where
  u : ∀ a, qn ratR (Z a) = ratR.one
  t : ∀ d z, Tz T d z → Z (d, z) = qo ratR
  a : ratO.le (Ad i j Z) s

/-- the constant of the links -/
def c1 : Q := cN ratR (TorFlat.Nt T.v L * TorFlat.Nt T.v L)
/-- the constant of the commutators -/
def c2 : Q := cN ratR (16 * (L * L) * (16 * (L * L)))

include hq hp hN hM in
/-- **the base of a configuration** -/
theorem base (s : Q) (s0 : ratO.le ratR.zero s) (ρ h : Q) (hh : Pos ratR ratO h) (hg : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul h h)))) (p1 : ratO.le (ratR.add ρ ρ) ratR.one)
    (hc : ratO.le (ratR.add (ratR.mul (c2 L) s) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul h h))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul h h))) ρ)))
    (e0 e2 σ : Q) (σ0 : ratO.le ratR.zero σ)
    (hσ : ratO.le (ratR.add (ratR.add (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))) (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))))
      (ratR.add (ratR.add (ratR.add e2 e2) (ratR.add (Bd ρ h) (Bd ρ h))) (ratR.add (ratR.add e2 e2) (ratR.add (Bd ρ h) (Bd ρ h))))) (ratR.mul σ σ))
    (Z : Nat × Bx i j → H4 Q) (hZ : Sm T s Z) :
    ∃ (v0 v1 v2 v3 : Q × Q) (a b c k : Q), n2 ratR v0 = ratR.one ∧ n2 ratR v1 = ratR.one ∧ n2 ratR v2 = ratR.one ∧ n2 ratR v3 = ratR.one ∧
      ratR.mul k (qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one ∧
      ∀ Z' : Nat × Bx i j → H4 Q, Sm T s Z' → (∀ d, d < 4 → ratO.le (qn ratR (di ratR (Ho Z' N M d) (Ho Z N M d))) e2) →
        ∀ Y : Nat × Bx i j → H4 Q, (∀ d z, 4 ≤ d → Y (d, z) = qo ratR) → (∀ d z, d < 4 → ratO.le (qn ratR (di ratR (Y (d, z)) (Z' (d, z)))) e0) →
          ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y l)) σ := by
  have nZ := BoxHol.near Z hZ.u s hZ.a T hZ.t N M q p hq hp L hN hM s0
  obtain ⟨U, k, hk, uw, uz, hv⟩ := any (Ho Z N M) (BoxHol.ho_un Z hZ.u N M) (ratR.mul (c2 L) s) ρ h nZ.2 hh hg p1 hc
  obtain ⟨v0, v1, v2, v3, h0, h1, h2, h3, hw⟩ := four (fun μ v => ratO.le (qn ratR (di ratR (au ratR U k (Ho Z N M μ)) (tt ratR v))) (Bd ρ h)) hv
  obtain ⟨a, b, c, e⟩ := axis U uw uz
  subst e
  refine ⟨v0, v1, v2, v3, a, b, c, k, h0, h1, h2, h3, hk, fun Z' hZ' hG Y Y4 hY l => ?_⟩
  have n' := (BoxHol.near Z' hZ'.u s hZ'.a T hZ'.t N M q p hq hp L hN hM s0).1
  refine BoxSee.sees Y Y4 (Ho Z' N M) (Ho Z N M) _ k hk v0 v1 v2 v3 h0 h1 h2 h3 (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))) e2 (Bd ρ h) σ σ0 (fun d z hd => ?_) hG hw hσ l
  refine BoxSee.tri _ (Z' (d, z)) _ _ _ (hY d z hd) ?_
  have un : qn ratR (cl i j d z (Ho Z' N M d) (qo ratR)) = ratR.one :=
    BoxSee.cl_2 (fun (x : H4 Q) (_ : Unit) => qn ratR x = ratR.one) d z _ _ () () (fun _ => BoxHol.ho_un Z' hZ'.u N M d) (by
      dsimp only [qo, qn, nr, TwistGap.dot]
      lib_ring)
  rw [← dfd _ _ un]
  exact n' d z hd
end

end BaseAny
#print axioms BaseAny.far
#print axioms BaseAny.ps_le
#print axioms BaseAny.any
#print axioms BaseAny.four
#print axioms BaseAny.axis
#print axioms BaseAny.dfd
#print axioms BaseAny.base
