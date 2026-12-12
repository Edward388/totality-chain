/-
  ym/HaarGenE — T45C-g1 step 21 (polynomial model, part 5): every Haar integral h of a gauge group G
  (stmt/clay/GaugeGrp.HaarOK) gives a code-indexed certified Haar structure (ym/HaarE) on the box of L links:
    codes        rational polynomials MP in the link coordinates
    ev           the value at a configuration (ym/HaarGenI.evC: link b valued by σ_b, beyond the list by 1)
    Cert F       F equals, at every configuration, a nonnegative combination of squares plus an element of the ideal
                 of the group equations on the links of the box (ym/HaarGenJ.IdealE)
    I            the product Haar integral over the L links (ym/HaarGenP.integN; integG of WilsonG for L = nLinks H)
  The laws: I_ext and indep from ym/HaarGenI, positivity from ym/HaarGenS (squares) and ym/HaarGenJ (ideal).
    haarGen      the structure
  Lean 4 core only, no axioms.
-/
import ym.HaarGenJ
import ym.HaarE

namespace HaarGenE

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI
  HaarGenS HaarGenJ Open.YangMillsC.RatORing

theorem mQ (a b : Q) : mulQ a b = ratR.mul a b := rfl
theorem aQ (a b : Q) : addQ a b = ratR.add a b := rfl
theorem ngQ (a : Q) : negQ a = ratR.neg a := rfl
theorem zQ : zeroQ = ratR.zero := rfl
theorem oQ : oneQ = ratR.one := rfl

/-- rewrite the raw operations of Q into those of ratR, then lib_ring -/
macro "q_ring" : tactic => `(tactic| ((repeat (first | rw [HaarGenE.mQ] | rw [HaarGenE.aQ] | rw [HaarGenE.ngQ] | rw [HaarGenE.zQ] | rw [HaarGenE.oQ])); (first | done | lib_ring)))

/-- Σ_{(d,q) ∈ D} d q² -/
def sosL : List (Q × MP) → MP
  | [] => []
  | e :: D => mpAdd (mpScale e.1 [] (mpMul e.2 e.2)) (sosL D)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem evC_add (F H : MP) (c : List (Nat → Q)) : evC G.N (mpAdd F H) c = ratR.add (evC G.N F c) (evC G.N H c) :=
  evP_add _ F H

theorem evC_scale0 (k : Q) (F : MP) (c : List (Nat → Q)) : evC G.N (mpScale k [] F) c = ratR.mul k (evC G.N F c) := by
  show evP _ _ = _
  rw [evP_scale]
  show ratR.mul (ratR.mul k ratR.one) (evC G.N F c) = _
  generalize evC G.N F c = x
  q_ring

theorem evC_sosL_app (c : List (Nat → Q)) : ∀ D1 D2 : List (Q × MP),
    evC G.N (sosL (D1 ++ D2)) c = ratR.add (evC G.N (sosL D1) c) (evC G.N (sosL D2) c)
  | [], D2 => by
    show evC G.N (sosL D2) c = ratR.add ratR.zero (evC G.N (sosL D2) c)
    generalize evC G.N (sosL D2) c = x
    q_ring
  | e :: D1, D2 => by
    show evC G.N (mpAdd _ (sosL (D1 ++ D2))) c = ratR.add (evC G.N (mpAdd _ (sosL D1)) c) _
    rw [evC_add, evC_add, evC_sosL_app c D1 D2]
    generalize evC G.N (mpScale e.1 [] (mpMul e.2 e.2)) c = a
    q_ring

/-- the products of the entries of e with those of D -/
def mulE (e : Q × MP) (D : List (Q × MP)) : List (Q × MP) := D.map (fun e2 => (mulQ e.1 e2.1, mpMul e.2 e2.2))

def prodD : List (Q × MP) → List (Q × MP) → List (Q × MP)
  | [], _ => []
  | e :: D1, D2 => mulE e D2 ++ prodD D1 D2

theorem evC_mulE (e : Q × MP) (c : List (Nat → Q)) : ∀ D : List (Q × MP),
    evC G.N (sosL (mulE e D)) c = ratR.mul (evC G.N (mpScale e.1 [] (mpMul e.2 e.2)) c) (evC G.N (sosL D) c)
  | [] => by show ratR.zero = ratR.mul _ ratR.zero; q_ring
  | e2 :: D => by
    show evC G.N (mpAdd (mpScale (mulQ e.1 e2.1) [] (mpMul (mpMul e.2 e2.2) (mpMul e.2 e2.2))) (sosL (mulE e D))) c =
      ratR.mul _ (evC G.N (mpAdd (mpScale e2.1 [] (mpMul e2.2 e2.2)) (sosL D)) c)
    rw [evC_add, evC_add, evC_mulE e c D, evC_scale0, evC_scale0, evC_scale0, evC_mul, evC_mul, evC_mul, evC_mul]
    generalize evC G.N e.2 c = x; generalize evC G.N e2.2 c = y; generalize evC G.N (sosL D) c = z
    show ratR.add (ratR.mul (ratR.mul e.1 e2.1) _) _ = _
    q_ring

theorem evC_prodD (c : List (Nat → Q)) (D2 : List (Q × MP)) : ∀ D1 : List (Q × MP),
    evC G.N (sosL (prodD D1 D2)) c = ratR.mul (evC G.N (sosL D1) c) (evC G.N (sosL D2) c)
  | [] => by show ratR.zero = ratR.mul ratR.zero _; q_ring
  | e :: D1 => by
    show evC G.N (sosL (mulE e D2 ++ prodD D1 D2)) c = ratR.mul (evC G.N (mpAdd _ (sosL D1)) c) _
    rw [evC_sosL_app, evC_mulE, evC_prodD c D2 D1, evC_add]
    generalize evC G.N (mpScale e.1 [] (mpMul e.2 e.2)) c = a
    q_ring

theorem prodD_nn (D2 : List (Q × MP)) (h2 : ∀ e, e ∈ D2 → ratO.le ratR.zero e.1) : ∀ D1 : List (Q × MP),
    (∀ e, e ∈ D1 → ratO.le ratR.zero e.1) → ∀ e, e ∈ prodD D1 D2 → ratO.le ratR.zero e.1
  | [], _ => fun _ he => nomatch he
  | e1 :: D1, h1 => fun e he => by
    rcases MPIdent.mem_app_or he with h' | h'
    · have : ∀ L : List (Q × MP), (∀ e2, e2 ∈ L → ratO.le ratR.zero e2.1) → ∀ e, e ∈ mulE e1 L → ratO.le ratR.zero e.1 := by
        intro L
        induction L with
        | nil => intro _ _ he; nomatch he
        | cons e2 L ih =>
          intro hL e he
          cases he with
          | head => exact ratO.mul_nonneg _ _ (h1 e1 (List.Mem.head _)) (hL e2 (List.Mem.head _))
          | tail _ he' => exact ih (fun e3 h3 => hL e3 (List.Mem.tail _ h3)) e he'
      exact this D2 h2 e h'
    · exact prodD_nn D2 h2 D1 (fun e' h'' => h1 e' (List.Mem.tail _ h'')) e h'

theorem halfD_nn (k : Q) (hk : ratO.le ratR.zero k) : ∀ D : List (Q × MP), (∀ e, e ∈ D → ratO.le ratR.zero e.1) →
    ∀ e, e ∈ D.map (fun e => (mulQ k e.1, e.2)) → ratO.le ratR.zero e.1
  | [], _ => fun _ he => nomatch he
  | e1 :: D, hD => fun e he => by
    cases he with
    | head => exact ratO.mul_nonneg _ _ hk (hD e1 (List.Mem.head _))
    | tail _ he' => exact halfD_nn k hk D (fun e' h' => hD e' (List.Mem.tail _ h')) e he'

theorem evC_halfD (k : Q) (c : List (Nat → Q)) : ∀ D : List (Q × MP),
    evC G.N (sosL (D.map (fun e => (mulQ k e.1, e.2)))) c = ratR.mul k (evC G.N (sosL D) c)
  | [] => by show ratR.zero = ratR.mul k ratR.zero; q_ring
  | e :: D => by
    show evC G.N (mpAdd (mpScale (mulQ k e.1) [] (mpMul e.2 e.2)) _) c = ratR.mul k (evC G.N (mpAdd _ (sosL D)) c)
    rw [evC_add, evC_add, evC_halfD k c D, evC_scale0, evC_scale0]
    show ratR.add (ratR.mul (ratR.mul k e.1) _) _ = _
    generalize evC G.N (mpMul e.2 e.2) c = a
    q_ring

/-! ## the ideal of the box -/

theorem evC_idealP_app (c : List (Nat → Q)) : ∀ g1 g2 : List (Nat × MP × MP),
    evC G.N (idealP G (g1 ++ g2)) c = ratR.add (evC G.N (idealP G g1) c) (evC G.N (idealP G g2) c)
  | [], g2 => by
    show evC G.N (idealP G g2) c = ratR.add ratR.zero (evC G.N (idealP G g2) c)
    generalize evC G.N (idealP G g2) c = x
    q_ring
  | g :: g1, g2 => by
    show evC G.N (mpAdd _ (idealP G (g1 ++ g2))) c = ratR.add (evC G.N (mpAdd _ (idealP G g1)) c) _
    rw [evC_add, evC_add, evC_idealP_app c g1 g2]
    generalize evC G.N (mpMul (shiftB G g.1 g.2.1) g.2.2) c = a
    q_ring

def mulG (r : MP) (gs : List (Nat × MP × MP)) : List (Nat × MP × MP) := gs.map (fun g => (g.1, g.2.1, mpMul g.2.2 r))

theorem evC_mulG (r : MP) (c : List (Nat → Q)) : ∀ gs : List (Nat × MP × MP),
    evC G.N (idealP G (mulG r gs)) c = ratR.mul (evC G.N (idealP G gs) c) (evC G.N r c)
  | [] => by show ratR.zero = ratR.mul ratR.zero _; q_ring
  | g :: gs => by
    show evC G.N (mpAdd (mpMul (shiftB G g.1 g.2.1) (mpMul g.2.2 r)) (idealP G (mulG r gs))) c =
      ratR.mul (evC G.N (mpAdd (mpMul (shiftB G g.1 g.2.1) g.2.2) (idealP G gs)) c) _
    rw [evC_add, evC_add, evC_mulG r c gs, evC_mul, evC_mul, evC_mul]
    generalize evC G.N (shiftB G g.1 g.2.1) c = a; generalize evC G.N g.2.2 c = b
    generalize evC G.N (idealP G gs) c = z; generalize evC G.N r c = y
    q_ring

theorem mulG_ok (n : Nat) (r : MP) : ∀ gs : List (Nat × MP × MP),
    (∀ g, g ∈ gs → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) →
    ∀ g, g ∈ mulG r gs → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1
  | [], _ => fun _ hg => nomatch hg
  | g0 :: gs, hgs => fun g hg => by
    cases hg with
    | head => exact hgs g0 (List.Mem.head _)
    | tail _ hg' => exact mulG_ok n r gs (fun g' h' => hgs g' (List.Mem.tail _ h')) g hg'

theorem app_ok (n : Nat) (g1 g2 : List (Nat × MP × MP))
    (h1 : ∀ g, g ∈ g1 → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1)
    (h2 : ∀ g, g ∈ g2 → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) :
    ∀ g, g ∈ g1 ++ g2 → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1 := fun g hg => by
  rcases MPIdent.mem_app_or hg with h' | h'
  · exact h1 g h'
  · exact h2 g h'

theorem ideal_app (n : Nat) (J1 J2 : MP) (h1 : IdealE G n J1) (h2 : IdealE G n J2) : IdealE G n (mpAdd J1 J2) := by
  obtain ⟨g1, o1, e1⟩ := h1
  obtain ⟨g2, o2, e2⟩ := h2
  exact ⟨g1 ++ g2, app_ok G n g1 g2 o1 o2, fun c => by rw [evC_add, evC_idealP_app, e1, e2]⟩

theorem ideal_mul (n : Nat) (J r : MP) (hJ : IdealE G n J) : IdealE G n (mpMul J r) := by
  obtain ⟨gs, o, e⟩ := hJ
  exact ⟨mulG r gs, mulG_ok G n r gs o, fun c => by rw [evC_mul, evC_mulG, e]; rfl⟩

theorem ideal_ext (n : Nat) (J J' : MP) (e : ∀ c, evC G.N J c = evC G.N J' c) (hJ : IdealE G n J) : IdealE G n J' := by
  obtain ⟨gs, o, e'⟩ := hJ
  exact ⟨gs, o, fun c => (e c).symm.trans (e' c)⟩

theorem ideal_nil (n : Nat) : IdealE G n [] := ⟨[], (fun _ hg => nomatch hg), fun _ => rfl⟩

/-! ## certificates -/

/-- F is a nonnegative combination of squares plus an element of the ideal of the n links, at every encoded
    configuration -/
def CertP {Gc : Type} (enc : List Gc → List (Nat → Q)) (n : Nat) (F : MP) : Prop :=
  ∃ (D : List (Q × MP)) (J : MP), (∀ e, e ∈ D → ratO.le ratR.zero e.1) ∧ IdealE G n J ∧
    ∀ y, evC G.N F (enc y) = ratR.add (evC G.N (sosL D) (enc y)) (evC G.N J (enc y))

theorem integN_sosL (n : Nat) : ∀ D : List (Q × MP), (∀ e, e ∈ D → ratO.le ratR.zero e.1) →
    (∀ q : MP, ratO.le ratR.zero (integN G h n (mpMul q q))) → ratO.le ratR.zero (integN G h n (sosL D))
  | [], _, _ => ratO.le_refl _
  | e :: D, hD, hq => by
    show ratO.le ratR.zero (integN G h n (mpAdd _ _))
    rw [integN_app, integN_scale]
    exact nn_add (ratO.mul_nonneg _ _ (hD e (List.Mem.head _)) (hq _))
      (integN_sosL n D (fun e' he' => hD e' (List.Mem.tail _ he')) hq)

theorem foldr_one : ∀ l : List Nat, l.foldr (fun _ acc => mulQ oneQ acc) oneQ = oneQ
  | [] => rfl
  | _ :: l => by
    show ratR.mul ratR.one (l.foldr (fun _ acc => mulQ oneQ acc) oneQ) = ratR.one
    rw [foldr_one l]; show ratR.mul ratR.one ratR.one = ratR.one; q_ring

include hh in
theorem integN_one (n : Nat) : integN G h n (mpC oneQ) = oneQ := by
  show addQ (mulQ oneQ ((List.range n).foldr (fun b acc => mulQ (h [(oneQ, blockPart (2 * G.N * G.N) b [])]) acc) oneQ)) zeroQ = oneQ
  have e : ∀ b, h [(oneQ, blockPart (2 * G.N * G.N) b [])] = oneQ := fun _ => hh.norm
  rw [show (List.range n).foldr (fun b acc => mulQ (h [(oneQ, blockPart (2 * G.N * G.N) b [])]) acc) oneQ =
      (List.range n).foldr (fun _ acc => mulQ oneQ acc) oneQ from by
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons b l ih => show mulQ _ _ = mulQ _ _; rw [e b, ih], foldr_one]
  show ratR.add (ratR.mul ratR.one ratR.one) ratR.zero = ratR.one
  q_ring

theorem integN_smul (n : Nat) (a : Q) (F : MP) : integN G h n (mpMul (mpC a) F) = mulQ a (integN G h n F) := by
  show integN G h n (mpAdd (mpScale a [] F) []) = _
  rw [integN_app, integN_scale]
  show ratR.add _ ratR.zero = _
  q_ring

theorem evC_const (a : Q) (c : List (Nat → Q)) : evC G.N (mpC a) c = a := by
  show ratR.add (ratR.mul a ratR.one) ratR.zero = a
  q_ring

theorem evC_neg (F : MP) (c : List (Nat → Q)) : evC G.N (mpNeg F) c = ratR.neg (evC G.N F c) := by
  show evC G.N (mpScale (negQ oneQ) [] F) c = _
  rw [evC_scale0]
  show ratR.mul (ratR.neg ratR.one) _ = _
  q_ring

theorem app_ok' (D1 D2 : List (Q × MP)) (n1 : ∀ e, e ∈ D1 → ratO.le ratR.zero e.1) (n2 : ∀ e, e ∈ D2 → ratO.le ratR.zero e.1) :
      ∀ e, e ∈ D1 ++ D2 → ratO.le ratR.zero e.1 := fun e he => by
    rcases MPIdent.mem_app_or he with h' | h'
    · exact n1 e h'
    · exact n2 e h'

theorem two_ne' : addQ oneQ oneQ ≠ zeroQ := PsdSos.two_ne ratR ratO one_ne one_nn

theorem half_nn : ratO.le ratR.zero (invQ (addQ oneQ oneQ)) := by
  have h : ratPos.nn (invQ (addQ oneQ oneQ)) := LibOF.nn_inv ratR ratPos ratOF (addQ oneQ oneQ)
    (ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) (LibOF.nn_one ratR ratPos)) two_ne'
  rw [RatORing.le_iff]
  have e : LibRing.sub ratR (invQ (addQ oneQ oneQ)) ratR.zero = invQ (addQ oneQ oneQ) := by
    unfold LibRing.sub
    generalize invQ (addQ oneQ oneQ) = t
    lib_ring
  rw [e]; exact h

include hh in
/-- **the polynomial model on encoded configurations**: link values Gc, a configuration y of L of them is encoded as
    a configuration enc y of n links (onto the configurations of length n), a mask S on the L links as dbl S on the n
    links (dependence transported by htr) -/
def haarGenD {Gc : Type} (enc : List Gc → List (Nat → Q)) (L n : Nat)
    (hsurj : ∀ c : List (Nat → Q), c.length = n → ∃ y, enc y = c)
    (dbl : List Bool → List Bool) (hdl : ∀ S, S.length = L → (dbl S).length = n)
    (hdj : ∀ S T, Factor.disjM S T → Factor.disjM (dbl S) (dbl T))
    (htr : ∀ (S : List Bool) (F : MP), Indep.depOn S (fun y => evC G.N F (enc y)) → depOnN n (dbl S) (evC G.N F)) :
    HaarE.HaarE ratR ratO Gc L where
  A := MP
  ev := fun F y => evC G.N F (enc y)
  add := mpAdd
  mul := mpMul
  const := mpC
  neg := mpNeg
  ev_add := fun F H y => evC_add G F H (enc y)
  ev_mul := fun F H y => evC_mul G F H (enc y)
  ev_const := fun a y => evC_const G a (enc y)
  ev_neg := fun F y => evC_neg G F (enc y)
  Cert := CertP G enc n
  cert_add := fun F H hF hH => by
    obtain ⟨D1, J1, n1, i1, e1⟩ := hF
    obtain ⟨D2, J2, n2, i2, e2⟩ := hH
    refine ⟨D1 ++ D2, mpAdd J1 J2, app_ok' D1 D2 n1 n2, ideal_app G n J1 J2 i1 i2, fun y => ?_⟩
    rw [evC_add G F H, evC_sosL_app, evC_add G J1 J2, e1, e2]
    generalize evC G.N (sosL D1) (enc y) = a; generalize evC G.N (sosL D2) (enc y) = b
    generalize evC G.N J1 (enc y) = x; generalize evC G.N J2 (enc y) = w
    q_ring
  cert_mul := fun F H hF hH => by
    obtain ⟨D1, J1, n1, i1, e1⟩ := hF
    obtain ⟨D2, J2, n2, i2, e2⟩ := hH
    refine ⟨prodD D1 D2, mpAdd (mpMul J1 H) (mpMul J2 (sosL D1)), prodD_nn D2 n2 D1 n1,
      ideal_app G n _ _ (ideal_mul G n J1 H i1) (ideal_mul G n J2 _ i2), fun y => ?_⟩
    rw [evC_mul G F H, evC_prodD, evC_add G (mpMul J1 H) (mpMul J2 (sosL D1)), evC_mul G J1 H, evC_mul G J2 (sosL D1),
      e1, e2]
    generalize evC G.N (sosL D1) (enc y) = a; generalize evC G.N (sosL D2) (enc y) = b
    generalize evC G.N J1 (enc y) = x; generalize evC G.N J2 (enc y) = w
    q_ring
  cert_const := fun a ha => ⟨[(a, mpC oneQ)], [], (fun e he => by
      cases he with
      | head => exact ha
      | tail _ h' => nomatch h'), ideal_nil G n, fun y => by
      show evC G.N (mpC a) (enc y) = ratR.add (evC G.N (mpAdd (mpScale a [] (mpMul (mpC oneQ) (mpC oneQ))) []) (enc y)) ratR.zero
      rw [evC_add, evC_scale0, evC_mul, evC_const, evC_const]
      show a = ratR.add (ratR.add (ratR.mul a (ratR.mul ratR.one ratR.one)) ratR.zero) ratR.zero
      q_ring⟩
  cert_sq := fun F => ⟨[(oneQ, F)], [], (fun e he => by
      cases he with
      | head => exact one_nn
      | tail _ h' => nomatch h'), ideal_nil G n, fun y => by
      show evC G.N (mpMul F F) (enc y) = ratR.add (evC G.N (mpAdd (mpScale oneQ [] (mpMul F F)) []) (enc y)) ratR.zero
      rw [evC_add, evC_scale0]
      show _ = ratR.add (ratR.add (ratR.mul ratR.one _) ratR.zero) ratR.zero
      q_ring⟩
  cert_ext := fun F H e hF => by
    obtain ⟨D, J, n0, i, e1⟩ := hF
    exact ⟨D, J, n0, i, fun y => (e y).symm.trans (e1 y)⟩
  cert_half := fun F hF => by
    obtain ⟨D, J, n0, i, e1⟩ := hF
    have hk : ratO.le ratR.zero (invQ (addQ oneQ oneQ)) := half_nn
    refine ⟨D.map (fun e => (mulQ (invQ (addQ oneQ oneQ)) e.1, e.2)), mpMul J (mpC (invQ (addQ oneQ oneQ))),
      halfD_nn _ hk D n0, ideal_mul G n J _ i, fun y => ?_⟩
    have e2 := e1 y
    rw [evC_add] at e2
    rw [evC_halfD, evC_mul G J, evC_const]
    have h2 : ratR.mul (addQ oneQ oneQ) (invQ (addQ oneQ oneQ)) = ratR.one := mul_invQ _ two_ne'
    generalize evC G.N (sosL D) (enc y) = a at e2 ⊢; generalize evC G.N J (enc y) = b at e2 ⊢
    generalize evC G.N F (enc y) = x at e2 ⊢
    generalize invQ (addQ oneQ oneQ) = t at h2 ⊢
    have t1 : x = ratR.mul (ratR.mul (addQ oneQ oneQ) t) x := by rw [h2]; q_ring
    rw [t1]
    have t2 : ratR.mul (ratR.mul (addQ oneQ oneQ) t) x = ratR.mul t (ratR.add x x) := by
      show ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) t) x = _
      q_ring
    rw [t2, e2]
    q_ring
  I := integN G h n
  I_add := fun F H => integN_app G h n F H
  I_smul := fun a F => integN_smul G h n a F
  I_one := integN_one G h hh n
  I_pos := fun F hF => by
    obtain ⟨D, J, n0, i, e1⟩ := hF
    rw [integN_ext G h hh n F (mpAdd (sosL D) J) (fun c hc => by
        obtain ⟨y, hy⟩ := hsurj c hc
        rw [evC_add, ← hy]; exact e1 y), integN_app,
      integN_ideal G h hh n J i]
    show ratO.le ratR.zero (ratR.add _ ratR.zero)
    rw [show ratR.add (integN G h n (sosL D)) ratR.zero = integN G h n (sosL D) from by q_ring]
    exact integN_sosL G h n D n0 (integN_sq G h hh n)
  I_ext := fun F H e => integN_ext G h hh n F H (fun c hc => by
    obtain ⟨y, hy⟩ := hsurj c hc
    rw [← hy]; exact e y)
  indep := fun S T F H hS hT hd hF hH =>
    integN_indep G h hh n (dbl S) (dbl T) F H (hdl S hS) (hdl T hT) (hdj S T hd) (htr S F hF) (htr T H hH)

include hh in
/-- **the polynomial model: a certified Haar structure on codes for every Haar integral of a gauge group** -/
def haarGen (L : Nat) : HaarE.HaarE ratR ratO (Nat → Q) L :=
  haarGenD G h hh (fun c => c) L L (fun c _ => ⟨c, rfl⟩) (fun S => S) (fun _ hS => hS) (fun _ _ hd => hd)
    (fun S F hF => depOnN_of L S _ hF)


end

end HaarGenE

#print axioms HaarGenE.haarGen
#print axioms HaarGenE.integN_one
#print axioms HaarGenE.evC_prodD
