/-
  lib/Handelman.lean — T46 shared library (G1905–G1909): Handelman-type positivity certificates checked by reflection.
  Generators g_1, …, g_n (expressions in x, y, z), terms (λ, e) with λ ∈ ℕ: H = Σ λ·∏ g_i^(e_i). If every coefficient of
  P − H is ≥ 0 (resp. P − H ≥ 0 on a box by bisection), then P ≥ 0 wherever x, y, z ≥ 0 and all g_i ≥ 0
  (resp. on the box intersected with {g_i ≥ 0}).

    allNN2, allNN3, pev_nn, pev2_nn, pev3_nn      nonnegative coefficients and variables ⇒ value ≥ 0      (G1905)
    prodE, handelE, handelOK, handel_sound          the certificate and its soundness                      (G1906)
    handelSubOK, handel_sub_sound, handel_box_sound  remainder checked by octree bisection                  (G1909)
    allSubOK, all_sub_sound                          a list of univariate expressions, one check           (G1908)
    demo1, demo2                                     examples                                               (G1907)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExprBounds

namespace LibHandelman
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernSub LibBernSub2 LibBernSub3 LibBernTri
  LibPolyExpr LibPolyExpr2 LibPolyExpr3 LibSubBox2 LibExprBounds

def allNN2 : List (List Int) → Bool
  | [] => true
  | r :: rs => allNN r && allNN2 rs

def allNN3 : List (List (List Int)) → Bool
  | [] => true
  | B :: Bs => allNN2 B && allNN3 Bs

def prodE : List PE3 → List Nat → PE3
  | [], _ => .c 1
  | _ :: _, [] => .c 1
  | g :: gs, k :: ks => .mul (.pow g k) (prodE gs ks)

def handelE (gs : List PE3) : List (Nat × List Nat) → PE3
  | [] => .c 0
  | (l, e) :: ts => .add (.mul (.c (Int.ofNat l)) (prodE gs e)) (handelE gs ts)

def handelOK (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat)) : Bool :=
  allNN3 (toRows3 (.add P (.neg (handelE gs ts))))

def handelSubOK (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat)) (m mm r k : Nat) : Bool :=
  subOK3 (toRows3 (.add P (.neg (handelE gs ts)))) m mm r k 0 0 0 0 0 0

def allSubOK (r k : Nat) : List PE → Bool
  | [] => true
  | e :: es => subOK (toList e) r k 0 1 && allSubOK r k es

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have e := O.add_le_add _ _ _ _ ha hb
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at e; exact e

theorem pev_nn (x : R) (hx : O.le K.zero x) : ∀ a : List Int, allNN a = true → O.le K.zero (pev K a x)
  | [], _ => O.le_refl _
  | c :: cs, h => by
    obtain ⟨hc, hcs⟩ := allNN_cons h
    exact nn_add K O _ _ (castZ_nn K O c hc) (O.mul_nonneg _ _ hx (pev_nn x hx cs hcs))

theorem pev2_nn (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) :
    ∀ rows : List (List Int), allNN2 rows = true → O.le K.zero (pev2 K rows x y)
  | [], _ => O.le_refl _
  | r :: rs, h => by
    obtain ⟨h1, h2⟩ := and_true' h
    exact nn_add K O _ _ (pev_nn K O y hy r h1) (O.mul_nonneg _ _ hx (pev2_nn x y hx hy rs h2))

/-- **G1905: nonnegative coefficients ⇒ nonnegative value on the positive orthant.** -/
theorem pev3_nn (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) :
    ∀ rows3 : List (List (List Int)), allNN3 rows3 = true → O.le K.zero (pev3 K rows3 x y z)
  | [], _ => O.le_refl _
  | B :: Bs, h => by
    obtain ⟨h1, h2⟩ := and_true' h
    exact nn_add K O _ _ (pev2_nn K O y z hy hz B h1) (O.mul_nonneg _ _ hx (pev3_nn x y z hx hy hz Bs h2))

def GensNN (x y z : R) : List PE3 → Prop
  | [] => True
  | g :: gs => O.le K.zero (evalE3 K g x y z) ∧ GensNN x y z gs

theorem prodE_nn (x y z : R) : ∀ (gs : List PE3) (e : List Nat), GensNN K O x y z gs → O.le K.zero (evalE3 K (prodE gs e) x y z)
  | [], _, _ => LibLCHeat.zero_le_one K O |> fun h => by
    show O.le K.zero (castZ K 1); show O.le K.zero (K.add K.one K.zero)
    rw [show K.add K.one K.zero = K.one by lib_ring]; exact h
  | _ :: _, [], _ => by
    show O.le K.zero (K.add K.one K.zero)
    rw [show K.add K.one K.zero = K.one by lib_ring]; exact LibLCHeat.zero_le_one K O
  | g :: gs, k :: ks, ⟨hg, hgs⟩ =>
    O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O _ hg k) (prodE_nn x y z gs ks hgs)

theorem handelE_nn (x y z : R) (gs : List PE3) (hg : GensNN K O x y z gs) :
    ∀ ts : List (Nat × List Nat), O.le K.zero (evalE3 K (handelE gs ts) x y z)
  | [] => O.le_refl _
  | (l, e) :: ts =>
    nn_add K O _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O l) (prodE_nn K O x y z gs e hg)) (handelE_nn x y z gs hg ts)

theorem split_nn (P H : R) (h1 : O.le K.zero (K.add P (K.neg H))) (h2 : O.le K.zero H) : O.le K.zero P := by
  have e := nn_add K O _ _ h1 h2
  rw [show K.add (K.add P (K.neg H)) H = P by lib_ring] at e; exact e

/-- **G1906: Handelman certificate ⇒ P ≥ 0** for x, y, z ≥ 0 with all generators ≥ 0. -/
theorem handel_sound (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat)) (h : handelOK P gs ts = true) (x y z : R)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) (hg : GensNN K O x y z gs) :
    O.le K.zero (evalE3 K P x y z) := by
  have h1 := pev3_nn K O x y z hx hy hz _ h
  rw [← eval3_toRows3] at h1
  exact split_nn K O _ _ h1 (handelE_nn K O x y z gs hg ts)

include h10 in
/-- **G1909: Handelman remainder checked by octree bisection ⇒ P ≥ 0 on [0, 1]³ ∩ {g_i ≥ 0}.** -/
theorem handel_sub_sound (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat)) (m mm r k : Nat)
    (h : handelSubOK P gs ts m mm r k = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) (hg : GensNN K O x y z gs) :
    O.le K.zero (evalE3 K P x y z) :=
  split_nn K O _ _ (expr3_sub K O h10 _ m mm r k h x y z hx hx1 hy hy1 hz hz1) (handelE_nn K O x y z gs hg ts)

include h10 in
/-- **The same on a rational box ∩ {g_i ≥ 0}**, unit cells by octree bisection. -/
theorem handel_box_sound (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat)) (m mm r k qn1 sn1 : Nat) (L1 : Int)
    (qn2 sn2 : Nat) (L2 : Int) (qn3 sn3 : Nat) (L3 : Int)
    (h : cellsOK (fun L1' => cellsOK (fun L2' => cellsOK (fun L3' =>
      subOK3 (toRows3 (.add P (.neg (handelE gs ts)))) m mm r k L1' qn1 L2' qn2 L3' qn3) L3 sn3) L2 sn2) L1 sn1 = true)
    (x y z : R) (hx : InW K O L1 qn1 sn1 x) (hy : InW K O L2 qn2 sn2 y) (hz : InW K O L3 qn3 sn3 z)
    (hg : GensNN K O x y z gs) : O.le K.zero (evalE3 K P x y z) :=
  split_nn K O _ _ (expr3_box_sub K O h10 _ m mm r k qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 h x y z hx hy hz)
    (handelE_nn K O x y z gs hg ts)

include h10 in
/-- **G1908: one check for a list of univariate expressions on [0, 1].** -/
theorem all_sub_sound (r k : Nat) (x : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    ∀ es : List PE, allSubOK r k es = true → ∀ e, e ∈ es → O.le K.zero (evalE K e x)
  | [], _, _, he => nomatch he
  | e :: es, h, e', he => by
    obtain ⟨h1, h2⟩ := and_true' h
    cases he with
    | head => exact expr_sub K O h10 e r k h1 x hx hx1
    | tail _ he' => exact all_sub_sound r k x hx hx1 es h2 e' he'

end

/-- 3 − 2x − 2y with generator 1 − x − y: 3 − 2x − 2y = 2·(1 − x − y) + 1. -/
def P1 : PE3 := .add (.add (.c 3) (.mul (.c (-2)) .X)) (.mul (.c (-2)) .Y)
def g1 : PE3 := .add (.add (.c 1) (.neg .X)) (.neg .Y)

/-- **Example (G1907): 0 ≤ 3 − 2x − 2y whenever x, y, z ≥ 0 and x + y ≤ 1** (one `rfl`). -/
theorem demo1 {R : Type} (K : CRing R) (O : ORing K) (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z)
    (hg : O.le K.zero (evalE3 K g1 x y z)) : O.le K.zero (evalE3 K P1 x y z) :=
  handel_sound K O P1 [g1] [(2, [1])] rfl x y z hx hy hz ⟨hg, trivial⟩

/-- 2 − 2xy = (1 − x)(1 + y) + (1 − y)(1 + x), generators 1 − x, 1 − y, 1 + y, 1 + x. -/
def P2 : PE3 := .add (.c 2) (.mul (.c (-2)) (.mul .X .Y))
def gA : PE3 := .add (.c 1) (.neg .X)
def gB : PE3 := .add (.c 1) (.neg .Y)
def gC : PE3 := .add (.c 1) .Y
def gD : PE3 := .add (.c 1) .X

/-- **Example: 0 ≤ 2 − 2xy whenever 0 ≤ x, y ≤ 1** (four generators, two terms, one `rfl`). -/
theorem demo2 {R : Type} (K : CRing R) (O : ORing K) (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z)
    (ha : O.le K.zero (evalE3 K gA x y z)) (hb : O.le K.zero (evalE3 K gB x y z))
    (hc : O.le K.zero (evalE3 K gC x y z)) (hd : O.le K.zero (evalE3 K gD x y z)) : O.le K.zero (evalE3 K P2 x y z) :=
  handel_sound K O P2 [gA, gB, gC, gD] [(1, [1, 0, 1, 0]), (1, [0, 1, 0, 1])] rfl x y z hx hy hz ⟨ha, hb, hc, hd, trivial⟩

end LibHandelman

#print axioms LibHandelman.pev_nn
#print axioms LibHandelman.pev2_nn
#print axioms LibHandelman.pev3_nn
#print axioms LibHandelman.prodE_nn
#print axioms LibHandelman.handelE_nn
#print axioms LibHandelman.handel_sound
#print axioms LibHandelman.handel_sub_sound
#print axioms LibHandelman.handel_box_sound
#print axioms LibHandelman.all_sub_sound
#print axioms LibHandelman.demo1
#print axioms LibHandelman.demo2

#print axioms LibHandelman.nn_add
#print axioms LibHandelman.split_nn
