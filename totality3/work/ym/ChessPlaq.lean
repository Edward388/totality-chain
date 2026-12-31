/-
  ym/ChessPlaq — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14d): the chessboard inequality in time for the powers of the defect of one plaquette.
  V is the kernel of one step of time of the Wilson action in a slice of sides L, at an even order of truncation, and d(x) = 1 − w(x) the defect of a plaquette of the slice.
    sp_val, df_val  d as a polynomial in the links of the first slice
    df_nn    d ≥ 0
    tr_pos   the trace of the powers of V is at least 1
    chess    **for every m and n = 2^k: tr(V d^(m+1) V · V^(2n−2))^n tr(V^(2n)) ≤ tr((V d^(m+1) V)^n) tr(V^(2n))^n**, at every coupling and every L, no other hypothesis
  So the mean of a power of the defect of one plaquette in space is at most the n-th root of the mean of the product of these powers over the n slices at every second time.
  The other directions and the mean of the filled product are not treated here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessIns
import ym.TrBox
import ym.PlaqMean
import ym.ObsBox

namespace ChessPlaq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux SliceTwist LatKer BoxKer BoxIter
open TwistGap UnitAct IntStar
open TwistBox (YL)
open RadMom (ab)
open PlaqMean (ec re4_cg)
open TrBox (re4_ab)
open ChessWord (F rm rp p2 p2_s)
open ChessKer (kw val)
open ChessIns (Dg Nn pd pE Ks)
open YMChain (Pos)

section
variable (L : Tr) (σ : Tr → Nat × Nat → Q) (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3)

/-- the plaquette in the links of the slice -/
def sp : MP := YL 2 ratR.one [pq L σ z p]
/-- its value -/
def wv (x : Cf) : Q := ratR.mul (ratR.mul ratR.one (σ z p)) (re4 (lq x (li L z p.1)) (lq x (li L (up3 L z p.1) p.2)) (lq x (li L (up3 L z p.2) p.1)) (lq x (li L z p.2)))

include hz hp in
theorem pq_lt : Lt (L.1 * L.2.1 * L.2.2 * 3) (pq L σ z p) := by
  have b : p.1 < 3 ∧ p.2 < 3 := pl3_all (fun p => p.1 < 3 ∧ p.2 < 3) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p hp
  exact ⟨li_lt L z p.1 hz b.1, li_lt L _ p.2 (up3_in L z hz p.1) b.2, li_lt L _ p.1 (up3_in L z hz p.2) b.1, li_lt L z p.2 hz b.2⟩

include hz hp in
theorem sp_val (x y : Cf) (hx : x.length = L.1 * L.2.1 * L.2.2 * 3) (ux : UC x) (uy : UC y) : evC SU2.N (sp L σ z p) (cat [x, y]) = wv L σ z p x := by
  obtain ⟨l1, l2, l3, l4⟩ := pq_lt L σ z hz p hp
  have up : ∀ d, d < L.1 * L.2.1 * L.2.2 * 3 → d < (x ++ y).length := fun d hd => by
    rw [LinkSign.len_app, hx]
    exact Nat.lt_of_lt_of_le hd (Nat.le_add_right _ _)
  have q : ∀ d, d < L.1 * L.2.1 * L.2.2 * 3 → lq (x ++ y) d = lq x d := fun d hd => lq_lo x y d (by rw [hx]; exact hd)
  have v : evC SU2.N (sp L σ z p) (x ++ y) = ss (tm ratR.one (lq (x ++ y))) [pq L σ z p] :=
    yl_val ratR.one _ (uc_app x y ux uy) _ (fun e he => by
      cases he with
      | head => exact ⟨up _ l1, up _ l2, up _ l3, up _ l4⟩
      | tail _ h' => exact nomatch h')
  rw [← OpPow.ecat x y, v, GBox.ss_one]
  exact congrArg (ratR.mul (ratR.mul ratR.one (σ z p))) (re4_cg (q _ l1) (q _ l2) (q _ l3) (q _ l4))

/-- **the defect** -/
def dK : MP := mpAdd (mpC ratR.one) (mpScale (ratR.neg ratR.one) [] (sp L σ z p))
def df (x : Cf) : Q := ratR.add ratR.one (ratR.neg (wv L σ z p x))

include hz hp in
theorem df_val : Dg (L.1 * L.2.1 * L.2.2 * 3) (dK L σ z p) (df L σ z p) := fun x y hx _ ux uy => by
  unfold dK df
  rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, ec, sp_val L σ z hz p hp x y hx ux uy]
  generalize wv L σ z p x = w
  lib_ring

variable (hs : ab ratR ratO (σ z p) ratR.one)

include hs in
theorem df_nn (x : Cf) (_ : x.length = L.1 * L.2.1 * L.2.2 * 3) (ux : UC x) : ratO.le ratR.zero (df L σ z p x) :=
  UVRec.to_sub ratR ratO _ _ (ObsBox.ab1 (σ z p) _ hs (re4_ab _ _ _ _ (lq_un x _ ux) (lq_un x _ ux) (lq_un x _ ux) (lq_un x _ ux))).1

variable (N : Nat) (g : Q)

theorem kf_ge (S : Nat) (K : Bool → MP) (h : G1 S (K false)) : ∀ n, G1 S (kw S K false (rp false n))
  | 0 => h
  | n + 1 => cmp_ge S _ _ h (kf_ge S K h n)

/-- **the traces without insertions** -/
theorem tr_pos (S : Nat) (V E : MP) (hV : G1 S V) (m k : Nat) : Pos ratR ratO (F (val S (Ks S V E m)) 0 (p2 k)) := by
  obtain ⟨n, e⟩ := p2_s k
  have o : ratO.le ratR.one (F (val S (Ks S V E m)) 0 (p2 k)) := by
    rw [e]
    exact tr_ge S _ (kf_ge S (Ks S V E m) (cmp_ge S V V hV hV) n)
  exact ⟨ratO.le_trans _ _ _ one_nn o, fun h => by
    rw [h] at o
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ o one_nn)⟩

include hz hp hs in
/-- **the chessboard inequality for the defect of a plaquette** -/
theorem chess (m k : Nat) :
    ratO.le (ratR.mul (ChessWord.sq (F (val (Sl L) (Ks (Sl L) (Vb L N g σ) (dK L σ z p) m)) 1 (rm 0 k)) k) (F (val (Sl L) (Ks (Sl L) (Vb L N g σ) (dK L σ z p) m)) 0 (p2 k)))
      (ratR.mul (F (val (Sl L) (Ks (Sl L) (Vb L N g σ) (dK L σ z p) m)) (p2 k) 0) (ChessWord.sq (F (val (Sl L) (Ks (Sl L) (Vb L N g σ) (dK L σ z p) m)) 0 (p2 k)) k)) := by
  have g1 : G1 (Sl L) (Vb L N g σ) := ker_ge _ _ N g _ _
  have sy : Sy (Sl L) (Vb L N g σ) := ker_sy _ _ _ g _ _ (ps_lt L σ) (ts_lt L)
  exact ChessIns.chess (Sl L) (Vb L N g σ) sy (fun x y hx hy ux uy => ratO.le_trans _ _ _ one_nn (g1 x y hx hy ux uy)) (dK L σ z p) (df L σ z p) (df_val L σ z hz p hp) (df_nn L σ z p hs) m k
    (tr_pos (Sl L) _ _ g1 m k)
end

end ChessPlaq
#print axioms ChessPlaq.pq_lt
#print axioms ChessPlaq.sp_val
#print axioms ChessPlaq.df_val
#print axioms ChessPlaq.df_nn
#print axioms ChessPlaq.kf_ge
#print axioms ChessPlaq.tr_pos
#print axioms ChessPlaq.chess
