/-
  ym/SmallPt — T45, CL1-b3 (Band0, region of BandP, step 47m-15dg): **the number of a configuration, read at a point of the grid of small action**.
    al_pts pts_al   the list of the grid and the points with indices below G
    ex1 fst         a finite test and the first point which passes it
    hw_n sft_n      a point x of the grid with |x_l| ≤ t moves a link by at most 2 t
    pp zz kk        the test, the configuration Z at the first point of small action, and the number of its four holonomies
    far             **if no point has small action the grid sum is at most E(K' − S₀) times the number of the points**
    cell            **all configurations with the number of a are within σ of 1, seen from one turned base, and close to a at every link**
  With ym/CellRep these are the cells; their number is that of the keys and does not contain the number of the links.  The Gaussian bounds in a cell are not put in here;
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCfg
import ym.BaseAny
import ym.GridKey
import ym.TrunStep

namespace SmallPt

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open GaugeNear (di)
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Cf cfG)
open CayLink (cy sv)
open SU2Char (cN)
open PivFun (fe)
open PivGau (Vn JJ)
open PivGrid (J1)
open ExpGain (ex)
open ActLow (Fa lam)
open ExpWei (xv)
open BoxTurn (gp Ad hw yt)
open BoxHol (cl Ho Rg)
open CellGrid (Al)
open GridCfg (yc tv fw pts gx rl)
open BaseAny (Sm c1 c2)
open TorBase (Bd)
open TorCurl (n2)

/-! ## the list of the grid -/

theorem rl_lt : ∀ n x, x ∈ rl n → x < n
  | n + 1, x, h => by
    have k : x = n ∨ x ∈ rl n := by
      cases h with
      | head => exact Or.inl rfl
      | tail _ m => exact Or.inr m
    cases k with
    | inl e =>
      rw [e]
      exact Nat.lt_succ_self n
    | inr m => exact Nat.lt_succ_of_lt (rl_lt n x m)
theorem lt_rl : ∀ n x, x < n → x ∈ rl n
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | n + 1, x, h => by
    cases Nat.lt_or_ge x n with
    | inl k => exact List.Mem.tail _ (lt_rl n x k)
    | inr k =>
      have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ h) k
      rw [e]
      exact List.Mem.head _

section
variable {A : Type}
theorem in_l (r : A) (t : List (Nat × A)) : ∀ (l : List Nat) (x : Nat), x ∈ l → (x, r) ∈ l.map (fun x => (x, r)) ++ t
  | _ :: l, x, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ m => exact List.Mem.tail _ (in_l r t l x m)
theorem in_r (r : A) (t : List (Nat × A)) (y : Nat × A) (h : y ∈ t) : ∀ l : List Nat, y ∈ l.map (fun x => (x, r)) ++ t
  | [] => h
  | _ :: l => List.Mem.tail _ (in_r r t y h l)
theorem in_c (r : A) (t : List (Nat × A)) (y : Nat × A) : ∀ l : List Nat, y ∈ l.map (fun x => (x, r)) ++ t → (y.1 ∈ l ∧ y.2 = r) ∨ y ∈ t
  | [], h => Or.inr h
  | x :: l, h => by
    have k : y = (x, r) ∨ y ∈ l.map (fun x => (x, r)) ++ t := by
      cases h with
      | head => exact Or.inl rfl
      | tail _ m => exact Or.inr m
    cases k with
    | inl e =>
      rw [e]
      exact Or.inl ⟨List.Mem.head _, rfl⟩
    | inr m =>
      cases in_c r t y l m with
      | inl q => exact Or.inl ⟨List.Mem.tail _ q.1, q.2⟩
      | inr q => exact Or.inr q

theorem gx_i (G x : Nat) (hx : x < G) (r : A) : ∀ m : List A, r ∈ m → (x, r) ∈ gx G m
  | a :: m, h => by
    have k : r = a ∨ r ∈ m := by
      cases h with
      | head => exact Or.inl rfl
      | tail _ m => exact Or.inr m
    cases k with
    | inl e =>
      rw [e]
      exact in_l a (gx G m) (rl G) x (lt_rl G x hx)
    | inr k => exact in_r a (gx G m) (x, r) (gx_i G x hx r m k) (rl G)
theorem gx_c (G : Nat) (y : Nat × A) : ∀ m : List A, y ∈ gx G m → y.1 < G ∧ y.2 ∈ m
  | a :: m, h => by
    cases in_c a (gx G m) y (rl G) h with
    | inl q =>
      rw [q.2]
      exact ⟨rl_lt G _ q.1, List.Mem.head _⟩
    | inr q =>
      have z := gx_c G y m q
      exact ⟨z.1, List.Mem.tail _ z.2⟩
end

theorem al_pts (G : Nat) : ∀ n (z : Vn Nat n), Al G n z → z ∈ pts G n
  | 0, _, _ => List.Mem.head _
  | n + 1, z, h => gx_i G z.1 h.1 z.2 (pts G n) (al_pts G n z.2 h.2)
theorem pts_al (G : Nat) : ∀ n (z : Vn Nat n), z ∈ pts G n → Al G n z
  | 0, _, _ => True.intro
  | n + 1, z, h => ⟨(gx_c G z (pts G n) h).1, pts_al G n z.2 (gx_c G z (pts G n) h).2⟩

/-! ## the first point which passes a test -/

section
variable {A : Type} (q : A → Bool)
def ex1 : List A → Bool
  | [] => false
  | a :: l => cond (q a) true (ex1 l)
def fst (d : A) : List A → A
  | [] => d
  | a :: l => cond (q a) a (fst d l)
theorem fst_t (d : A) : ∀ l, ex1 q l = true → q (fst q d l) = true ∧ fst q d l ∈ l
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    have h' : cond (q a) true (ex1 q l) = true := h
    show q (cond (q a) a (fst q d l)) = true ∧ cond (q a) a (fst q d l) ∈ a :: l
    cases e : q a with
    | true => exact ⟨e, List.Mem.head _⟩
    | false =>
      rw [e] at h'
      have k := fst_t d l h'
      exact ⟨k.1, List.Mem.tail _ k.2⟩
theorem ex1_f : ∀ l, ex1 q l = false → ∀ a, a ∈ l → q a = false
  | b :: l, h, a, m => by
    have h' : cond (q b) true (ex1 q l) = false := h
    cases e : q b with
    | true =>
      rw [e] at h'
      exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      cases m with
      | head => exact e
      | tail _ m => exact ex1_f l h' a m
end

/-! ## the size of a shift -/

theorem fe_b (G : Nat) (h e t : Q) (hX : ∀ x, x < G → ratO.le (ratR.mul (ratR.add e (ratR.mul (cN ratR x) h)) (ratR.add e (ratR.mul (cN ratR x) h))) (ratR.mul t t)) :
    ∀ n (z : Vn Nat n), Al G n z → ∀ l, ratO.le (ratR.mul (fe n (xv h e n z) l) (fe n (xv h e n z) l)) (ratR.mul t t)
  | 0, _, _, _ => by
    refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO t) ?_
    show ratR.add (ratR.mul t t) (ratR.neg (ratR.mul ratR.zero ratR.zero)) = _
    lib_ring
  | n + 1, z, hz, l => by
    show ratO.le (ratR.mul (PivFun.pk (fe n (xv h e n z.2) l) (ratR.add e (ratR.mul (cN ratR z.1) h)) (Nat.decLt l n)) (PivFun.pk (fe n (xv h e n z.2) l) (ratR.add e (ratR.mul (cN ratR z.1) h)) (Nat.decLt l n))) _
    cases Nat.decLt l n with
    | isTrue _ => exact fe_b G h e t hX n z.2 hz.2 l
    | isFalse _ => exact hX z.1 hz.1

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

theorem hw_n (x : Nat → Q) (t : Q) (h : ∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (a : Nat × Bx i j) : ratO.le (TwistGap.nr ratR (hw S x a)) (ratR.mul t t) := by
  have p1 : ratO.le (ratR.mul (pf T x a).1 (pf T x a).1) (ratR.mul t t) := cj_n _ x t h _
  have p2 : ratO.le (ratR.mul (pf T x a).2 (pf T x a).2) (ratR.mul t t) := cj_n _ x t h _
  have p3 : ratO.le (ratR.mul (gB S (ca T x) a.1 a.2) (gB S (ca T x) a.1 a.2)) (ratR.mul t t) := cj_n _ (ca T x) t (fun l => h _) _
  unfold BoxTurn.hw
  generalize pf T x a = q at p1 p2 ⊢
  generalize gB S (ca T x) a.1 a.2 = g at p3 ⊢
  have H : ratR.add HalfOb.hf HalfOb.hf = ratR.one := HalfOb.hf_e
  have f0 := TwistGap.sq0 ratR ratO HalfOb.hf
  refine ratO.le_trans _ (ratR.mul (ratR.mul (ratR.add HalfOb.hf HalfOb.hf) (ratR.add HalfOb.hf HalfOb.hf)) (ratR.mul t t)) _ ?_ (R2aAbs.leq ratR ratO _ _ (by rw [H, ratR.one_mul, ratR.one_mul]))
  show ratO.le (TwistGap.nr ratR ⟨ratR.mul HalfOb.hf q.1, ratR.mul HalfOb.hf q.2, ratR.mul HalfOb.hf g⟩) _
  generalize HalfOb.hf = f at f0
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ p1)) (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ p2)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ p3)) (ratO.mul_nonneg _ _ f0 (TwistGap.sq0 ratR ratO t)))) ?_
  dsimp only [TwistGap.nr, TwistGap.dot]
  lib_ring

theorem di_s (a b : H4 Q) : TwistGap.qn ratR (di ratR a b) = TwistGap.qn ratR (di ratR b a) := by
  cases a with | mk a0 a =>
  cases a
  cases b with | mk b0 b =>
  cases b
  dsimp only [di, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  lib_ring

/-- **a link and its shift** -/
theorem sft_n (x : Nat → Q) (t : Q) (t0 : ratO.le ratR.zero t) (h : ∀ l, ratO.le (ratR.mul (x l) (x l)) (ratR.mul t t)) (y : Cf ratR S.b) (d : Nat) (z : Bx i j) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S ((cfG ratR S.b).mu (tv S x) y) (d, z)))) (ratR.mul (ratR.add t t) (ratR.add t t)) := by
  have u := GridCfg.yc_u S y (d, z)
  rw [GridCfg.yc_tv S x y d hd z, di_s, ← GaugeNear.di_m1 ratR _ _ u]
  show ratO.le (TwistGap.qn ratR (m1 ratR (qm ratR (qm ratR (cy ratR (hw S x (d, z)) (invQ (sv ratR (hw S x (d, z))))) (yc S y (d, z))) (qc ratR (yc S y (d, z)))))) _
  rw [RectStokes.qm_assoc ratR, RectStokes.inv_r ratR _ u, RectStokes.qm_one ratR]
  exact (ShiftCo.cy_m1 ratR ratO _ _ t (mul_invQ _ (BoxLow.sv_pos _).2) (SphPos.inv_pos _ (BoxLow.sv_pos _)).1 t0 (hw_n S x t h (d, z))).2

/-! ## the number of a configuration -/

variable (io : Q) (Me : Nat) (h e : Q) (G : Nat) (S0 : Q) (nt ns kn : Nat)

/-- the configuration at a point of the grid -/
def at1 (y : Cf ratR S.b) (z : Vn Nat (T.b + S.b)) : Cf ratR S.b := (cfG ratR S.b).mu (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) y
/-- the test: the action is at most S₀ / λ -/
def tq (y : Cf ratR S.b) (z : Vn Nat (T.b + S.b)) : Bool := LibIVTRoot.sgnQ (ratR.add S0 (ratR.neg (ratR.mul (lam io Me) (Ad i j (yc S (at1 S h e y z))))))

theorem tq_t (y : Cf ratR S.b) (z : Vn Nat (T.b + S.b)) (k : tq S io Me h e S0 y z = true) : ratO.le (ratR.mul (lam io Me) (Ad i j (yc S (at1 S h e y z)))) S0 :=
  of_cert ratR ratO _ _ _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_t _ k)) rfl
theorem tq_f (y : Cf ratR S.b) (z : Vn Nat (T.b + S.b)) (k : tq S io Me h e S0 y z = false) : ratO.le S0 (ratR.mul (lam io Me) (Ad i j (yc S (at1 S h e y z)))) := by
  refine of_cert ratR ratO _ _ _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_f _ k)) ?_
  generalize ratR.mul (lam io Me) (Ad i j (yc S (at1 S h e y z))) = a
  lib_ring

def z0 : (n : Nat) → Vn Nat n
  | 0 => ()
  | n + 1 => (0, z0 n)

/-- **the test of a configuration** -/
def pp (y : Cf ratR S.b) : Bool := ex1 (tq S io Me h e S0 y) (pts G (T.b + S.b))
/-- **the configuration of small action** -/
def zz (y : Cf ratR S.b) : Nat × Bx i j → H4 Q := yc S (at1 S h e y (fst (tq S io Me h e S0 y) (z0 (T.b + S.b)) (pts G (T.b + S.b))))
/-- **the number** -/
def kk (y : Cf ratR S.b) : Nat := GridKey.code (GridKey.sz (kn + kn + 1) 4) (fun d => GridKey.key kn (Ho (zz S io Me h e G S0 y) nt ns d)) 4

theorem kk_lt (y : Cf ratR S.b) : kk S io Me h e G S0 nt ns kn y < GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4 := GridKey.code_lt _ _ 4 (fun _ _ => GridKey.key_lt kn _)

/-- **the grid sum without points of small action** -/
theorem far (i0 : ratO.le ratR.zero io) (K' : Q) (hK : ratO.le (ratR.mul (lam io Me) (ratR.mul (BoxLow.nP i j) BoxLow.q4)) K') (Nn : Nat) (y : Cf ratR S.b) (k : pp S io Me h e G S0 y = false) :
    ratO.le (GridAve.Sg (fun (z : Vn Nat (T.b + S.b)) y => (cfG ratR S.b).mu (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) y) (fw S (Nn + 1) (lam io Me) K') (pts G (T.b + S.b)) y)
      (ratR.mul (ex (Nn + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 G) (T.b + S.b) (fun _ => ratR.one))) := by
  rw [GridCfg.grid]
  refine CellGrid.none S io Me h e Nn G (yc S y) (GridCfg.yc_u S y) K' S0 i0 hK (fun z hz => ?_)
  have a := tq_f S io Me h e S0 y z (ex1_f _ _ k z (al_pts G _ z hz))
  unfold at1 at a
  rw [GridCfg.act] at a
  exact a

variable (q : HalfOb.Pt i → Nat) (p : HalfOb.Pt j → Nat) (hq : Rg i nt q) (hp : Rg j ns p) (L : Nat) (hN : nt + 1 ≤ L) (hM : ns + 1 ≤ L)
  (s : Q) (s0 : ratO.le ratR.zero s) (hs : ∀ A : Q, ratO.le (ratR.mul (lam io Me) A) S0 → ratO.le A s)
  (t : Q) (t0 : ratO.le ratR.zero t) (hX : ∀ x, x < G → ratO.le (ratR.mul (ratR.add e (ratR.mul (cN ratR x) h)) (ratR.add e (ratR.mul (cN ratR x) h))) (ratR.mul t t))

include hs in
/-- the configuration of small action has the properties of ym/BaseAny -/
theorem zz_sm (y : Cf ratR S.b) (k : pp S io Me h e G S0 y = true) : Sm T s (zz S io Me h e G S0 y) :=
  ⟨GridCfg.yc_u S _, GridCfg.yc_t S _, hs _ (tq_t S io Me h e S0 y _ (fst_t _ _ _ k).1)⟩

include t0 hX in
/-- and is near the configuration -/
theorem zz_n (y : Cf ratR S.b) (k : pp S io Me h e G S0 y = true) (d : Nat) (z : Bx i j) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (zz S io Me h e G S0 y (d, z)))) (ratR.mul (ratR.add t t) (ratR.add t t)) :=
  sft_n S _ t t0 (fe_b G h e t hX _ _ (pts_al G _ _ (fst_t _ _ _ k).2)) y d z hd

variable (δ : Q) (δ0 : ratO.le ratR.zero δ) (N0 : ratR.mul (cN ratR kn) (cN ratR kn) ≠ ratR.zero) (hδ : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR kn) (cN ratR kn)) (ratR.mul δ δ)))

include hs δ0 N0 hδ in
/-- the holonomies of two configurations with the same number -/
theorem same (a y : Cf ratR S.b) (ka : pp S io Me h e G S0 a = true) (ky : pp S io Me h e G S0 y = true) (E : kk S io Me h e G S0 nt ns kn a = kk S io Me h e G S0 nt ns kn y) (d : Nat) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (Ho (zz S io Me h e G S0 y) nt ns d) (Ho (zz S io Me h e G S0 a) nt ns d))) (ratR.mul δ δ) := by
  have e1 := GridKey.code_inj _ _ _ 4 (fun _ _ => GridKey.key_lt kn _) (fun _ _ => GridKey.key_lt kn _) E d hd
  exact (GridKey.near kn _ _ (BoxHol.ho_un _ (zz_sm S io Me h e G S0 s hs y ky).u nt ns d) (BoxHol.ho_un _ (zz_sm S io Me h e G S0 s hs a ka).u nt ns d) δ δ0 N0 hδ e1.symm).2

include hq hp hN hM s0 hs t0 hX δ0 N0 hδ in
/-- **the cell of a** -/
theorem cell (ρ r : Q) (hh : Pos ratR ratO r) (hg : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul r r)))) (p1 : ratO.le (ratR.add ρ ρ) ratR.one)
    (hc : ratO.le (ratR.add (ratR.mul (c2 L) s) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul r r))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul r r))) ρ)))
    (e0 : Q) (he0 : ratR.mul (ratR.add t t) (ratR.add t t) = e0) (σ : Q) (σ0 : ratO.le ratR.zero σ)
    (hσ : ratO.le (ratR.add (ratR.add (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))) (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))))
      (ratR.add (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add (Bd ρ r) (Bd ρ r))) (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add (Bd ρ r) (Bd ρ r))))) (ratR.mul σ σ))
    (a : Cf ratR S.b) (ka : pp S io Me h e G S0 a = true) :
    ∃ (v0 v1 v2 v3 : Q × Q) (a1 b1 c k : Q), n2 ratR v0 = ratR.one ∧ n2 ratR v1 = ratR.one ∧ n2 ratR v2 = ratR.one ∧ n2 ratR v3 = ratR.one ∧
      ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a1 c, ratR.mul b1 c, c⟩⟩ : H4 Q)) = ratR.one ∧
      ∀ y, pp S io Me h e G S0 y = true → kk S io Me h e G S0 nt ns kn a = kk S io Me h e G S0 nt ns kn y →
        ∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a1 c, ratR.mul b1 c, c⟩⟩ (yc S y) l)) σ := by
  subst he0
  obtain ⟨v0, v1, v2, v3, a1, b1, c, k, h0, h1, h2, h3, hk, H⟩ := BaseAny.base T nt ns q p hq hp L hN hM s s0 ρ r hh hg p1 hc _ _ σ σ0 hσ _ (zz_sm S io Me h e G S0 s hs a ka)
  exact ⟨v0, v1, v2, v3, a1, b1, c, k, h0, h1, h2, h3, hk, fun y ky E => H _ (zz_sm S io Me h e G S0 s hs y ky) (fun d hd => same S io Me h e G S0 nt ns kn s hs δ δ0 N0 hδ a y ka ky E d hd) _
    (fun d z hd => GridCfg.yc_4 S y d z hd) (fun d z hd => zz_n S io Me h e G S0 t t0 hX y ky d z hd)⟩

include hq hp hN hM s0 hs t0 hX δ0 N0 hδ in
/-- **two configurations with the same number are close at every link** -/
theorem close (e0 : Q) (he0 : ratR.mul (ratR.add t t) (ratR.add t t) = e0) (b : Q) (hb : ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s)) = b) (a y : Cf ratR S.b)
    (ka : pp S io Me h e G S0 a = true) (ky : pp S io Me h e G S0 y = true) (E : kk S io Me h e G S0 nt ns kn a = kk S io Me h e G S0 nt ns kn y) (d : Nat) (z : Bx i j) (hd : d < 4) :
    ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (yc S a (d, z)))) (ratR.add (ratR.add b b) (ratR.add (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add b b)) (ratR.add (ratR.add (ratR.mul δ δ) (ratR.mul δ δ)) (ratR.add b b)))) := by
  subst he0
  subst hb
  have o : TwistGap.qn ratR (qo ratR) = ratR.one := GridCfg.qo_u
  have w : ∀ y, pp S io Me h e G S0 y = true → ratO.le (TwistGap.qn ratR (di ratR (yc S y (d, z)) (cl i j d z (Ho (zz S io Me h e G S0 y) nt ns d) (qo ratR)))) (ratR.add (ratR.add (ratR.mul (ratR.add t t) (ratR.add t t)) (ratR.mul (ratR.add t t) (ratR.add t t))) (ratR.add (ratR.mul (c1 T L) s) (ratR.mul (c1 T L) s))) := fun y ky => by
    have m := zz_sm S io Me h e G S0 s hs y ky
    have n := (BoxHol.near _ m.u s m.a T m.t nt ns q p hq hp L hN hM s0).1 d z hd
    have un : TwistGap.qn ratR (cl i j d z (Ho (zz S io Me h e G S0 y) nt ns d) (qo ratR)) = ratR.one :=
      BoxSee.cl_2 (fun (x : H4 Q) (_ : Unit) => TwistGap.qn ratR x = ratR.one) d z _ _ () () (fun _ => BoxHol.ho_un _ m.u nt ns d) o
    rw [BaseAny.dfd _ _ un] at n
    exact BoxSee.tri _ _ _ _ _ (zz_n S io Me h e G S0 t t0 hX y ky d z hd) n
  refine BoxSee.tri _ _ _ _ _ (w y ky) ?_
  refine BoxSee.tri _ (cl i j d z (Ho (zz S io Me h e G S0 a) nt ns d) (qo ratR)) _ _ _ ?_ ?_
  · refine BoxSee.cl_2 (fun x y : H4 Q => ratO.le (TwistGap.qn ratR (di ratR x y)) (ratR.mul δ δ)) d z _ _ _ _ (fun _ => same S io Me h e G S0 nt ns kn s hs δ δ0 N0 hδ a y ka ky E d hd) ?_
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (TwistGap.sq0 ratR ratO δ)
    dsimp only [qo, di, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  · rw [di_s]
    exact w a ka
end

end SmallPt
#print axioms SmallPt.rl_lt
#print axioms SmallPt.lt_rl
#print axioms SmallPt.in_l
#print axioms SmallPt.in_r
#print axioms SmallPt.in_c
#print axioms SmallPt.gx_i
#print axioms SmallPt.gx_c
#print axioms SmallPt.al_pts
#print axioms SmallPt.pts_al
#print axioms SmallPt.fst_t
#print axioms SmallPt.ex1_f
#print axioms SmallPt.fe_b
#print axioms SmallPt.hw_n
#print axioms SmallPt.di_s
#print axioms SmallPt.sft_n
#print axioms SmallPt.tq_t
#print axioms SmallPt.tq_f
#print axioms SmallPt.kk_lt
#print axioms SmallPt.far
#print axioms SmallPt.zz_sm
#print axioms SmallPt.zz_n
#print axioms SmallPt.same
#print axioms SmallPt.cell
#print axioms SmallPt.close
