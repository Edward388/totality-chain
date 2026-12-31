/-
  ym/CellUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15cr): **the Boltzmann weight at the points of the fixed grid through every configuration of a cell, from above by one Gaussian weight**.
  The cell is that of ym/BoxSee: a rotation by a half turn and four pairs v.  The pivots E belong to the form of the base v read through the half turns Ro; their product is that of
  the form itself, whatever the rotation is (piv).
    ro_t     every number of Ro x is at most t if |x|² ≤ t²
    cell     **if the configuration Y is within s of 1 in the frame of the cell, |x|² ≤ t² and λ (action of the point x through Y) ≤ S₀, then
             E(K' − λ action) ≤ Q · Wi(E, shifts of Y)**, Q as in ym/ActUp
  Together with ym/BoxSee this holds for every configuration whose holonomies are near the reference ones.  The number of cells is not bounded here and configurations with all
  holonomies near the center are not covered; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxSee

namespace CellUp

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open HalfOb TreeAll AxOne FreeLnk GridBox
open TorCurl (tt n2 pm)
open PlaqMove (Nb)
open CurlMove (m1)
open SU2Char (cN)
open PivAdd (PD pd)
open PivFun (Is su fe)
open CellDbl (pvs)
open PivGau (Vn)
open PivGrid (Wi)
open TreeExp (T4)
open ActLow (as Fa lam)
open ExpWei (xv)
open BoxLow (nP)
open ActUp (Qa)
open BoxRot (Ro pn qn rn)
open BoxTurn (yt gp Ad)
open BoxSee (ce)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (a b c k : Q)
  (hk : ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : H4 Q)) = ratR.one)

include hk in
/-- **the pivots of a turned base** -/
theorem piv (v0 v1 v2 v3 : Q × Q) (μ : Q) (E' : PD (T.b + S.b)) (h : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ)) :
    ∃ E : PD (T.b + S.b), Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro S a b (ratR.mul k (ratR.mul c c)) f)) ∧ pd (T.b + S.b) E = pd (T.b + S.b) E' :=
  BoxRot.ro_inv S a b _ (BoxTurn.t_1 a b c k hk) E' _ h

include hk in
/-- the numbers of the turned point -/
theorem ro_t (x : Nat → Q) (t : Q) (hn : ratO.le (su (T.b + S.b) (fun l => ratR.mul (x l) (x l))) (ratR.mul t t)) (hx : ∀ l, T.b + S.b ≤ l → ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (l : Nat) :
    ratO.le (ratR.mul (Ro S a b (ratR.mul k (ratR.mul c c)) x l) (Ro S a b (ratR.mul k (ratR.mul c c)) x l)) (ratR.mul t t) := by
  cases Nat.lt_or_ge l (T.b + S.b) with
  | inl h =>
    have o := ModeSum.su_one (T.b + S.b) (fun l => ratR.mul (Ro S a b (ratR.mul k (ratR.mul c c)) x l) (Ro S a b (ratR.mul k (ratR.mul c c)) x l)) (fun m _ => TwistGap.sq0 ratR ratO _) l h
    rw [BoxSee.ro_l S a b c k hk x] at o
    exact ratO.le_trans _ _ _ o hn
  | inr h =>
    have e : Ro S a b (ratR.mul k (ratR.mul c c)) x l = x l := HalfTurn.al_n (pn S) (qn S) (rn S) a b _ x l _ (fun d _ =>
      ⟨fun e => Nat.lt_irrefl l (Nat.lt_of_lt_of_le (e ▸ BoxRot.pn_lt S d : l < T.b) (Nat.le_trans (Nat.le_add_right _ _) h)),
        fun e => Nat.lt_irrefl l (Nat.lt_of_lt_of_le (e ▸ BoxRot.qn_lt S d : l < T.b) (Nat.le_trans (Nat.le_add_right _ _) h)),
        fun e => Nat.lt_irrefl l (Nat.lt_of_lt_of_le (e ▸ Nat.add_lt_add_left d.2 T.b : l < T.b + S.b) h)⟩)
    rw [e]
    exact hx l h

variable (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include hk h0 h1 h2 h3 in
/-- **the weight at one point of the grid through a configuration of the cell** -/
theorem cell (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1))
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro S a b (ratR.mul k (ratR.mul c c)) f)))
    (Y : Nat × Bx i j → H4 Q) (uY : ∀ l, TwistGap.qn ratR (Y l) = ratR.one) (hT : ∀ d z, Tz T d z → Y (d, z) = qo ratR) (s : Q) (s0 : ratO.le ratR.zero s)
    (hs : ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y l)) s)
    (t : Q) (t0 : ratO.le ratR.zero t) (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (S00 : ratO.le ratR.zero S0)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.mul (nP i j) (BoxNear.ee ratR t s)) (ratR.mul μ (BoxUp.r2 T S t s))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B)
    (z : Vn Nat (T.b + S.b)) (hn : ratO.le (su (T.b + S.b) (fun l => ratR.mul (fe (T.b + S.b) (xv h e (T.b + S.b) z) l) (fe (T.b + S.b) (xv h e (T.b + S.b) z) l))) (ratR.mul t t))
    (a1 : ratO.le (ratR.mul (lam io M) (Ad i j (gp S (fe (T.b + S.b) (xv h e (T.b + S.b) z)) Y))) S0) :
    ratO.le (Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b) z)
      (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g)
        (Wi io M h e (pvs (T.b + S.b) E) (as h e (ce S v0 v1 v2 v3 a b c k (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)) (T.b + S.b) E) (T.b + S.b) z)) := by
  have tu := BoxTurn.turned S v0 v1 v2 v3 h0 h1 h2 h3 a b c k hk Y (fe (T.b + S.b) (xv h e (T.b + S.b) z))
  have al : ∀ l, ratO.le (ratR.mul (fe (T.b + S.b) (xv h e (T.b + S.b) z) l) (fe (T.b + S.b) (xv h e (T.b + S.b) z) l)) (ratR.mul t t) :=
    ActLow.fe_b (ratR.mul t t) (TwistGap.sq0 ratR ratO t) (T.b + S.b) (xv h e (T.b + S.b) z) (fun l hl =>
      ratO.le_trans _ _ _ (ModeSum.su_one (T.b + S.b) (fun l => ratR.mul (fe (T.b + S.b) (xv h e (T.b + S.b) z) l) (fe (T.b + S.b) (xv h e (T.b + S.b) z) l)) (fun m _ => TwistGap.sq0 ratR ratO _) l hl) hn)
  have m := BoxUp.up S v0 v1 v2 v3 (Ro S a b (ratR.mul k (ratR.mul c c))) (BoxSee.ro_l S a b c k hk) h0 h1 h2 h3 (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y) s hs
    (ce S v0 v1 v2 v3 a b c k (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y)) (fun x l hl => BoxSee.ce_s S v0 v1 v2 v3 a b c k hk _ x l hl)
    io i0 M h e B ε hB hε N P μ μ0 E' hE' E hE (fun d z h => BoxSee.one_t Y _ k hk v0 v1 v2 v3 T hT d z h) (fun l => BoxSee.yt_u Y uY _ k hk v0 v1 v2 v3 h0 h1 h2 h3 l) s0 t t0 K' S0 g w w0 hw S00 er her g2 hg hS hb z
    (ro_t S a b c k hk _ t hn (fun l _ => al l)) (by
      rw [tu] at a1
      exact a1)
  have q : Fa io M h e (N + 1) (fun x => Ad i j (gp S x Y)) K' (T.b + S.b) z = Fa io M h e (N + 1) (fun x => BoxLow.Ac S v0 v1 v2 v3 (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ Y) (Ro S a b (ratR.mul k (ratR.mul c c)) x)) K' (T.b + S.b) z := by
    unfold ActLow.Fa
    dsimp only
    rw [tu]
  rw [q]
  exact m

end

end CellUp
#print axioms CellUp.piv
#print axioms CellUp.ro_t
#print axioms CellUp.cell
