/-
  lib/acc/AccTypeL.lean — T46 shared library, P vs NP cell 5' (round 1250, large gates of one type on the chosen inputs).
  typeL_circ: a depth-2 circuit of standard MOD_6 gates made of large gates L with arbitrary weights plus gates G,
  whose top reads the number of gates on modulo 6 and computes the second count bit, has no eleven positions pairwise
  read by no common gate of G on which every large gate has one common weight (EqW), at an input that is 0 there.
  Pieces: cntW_one, cnt_app, Hx (large gates on as a 6-periodic function of the count), Lin (linear invariant),
  cntL, lin_set, convH, satXH_hc; the contradiction is AccSymLSem.symL.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymLCirc
namespace LibAccTypeL
open LibMod (md md_add_mul md_add_l)
open LibAccXm6W (cntGW gW cntW)
open LibAccSqAdd (setB wAt)
open LibAccB2Walsh (par cntB par_add)
open LibAccE2Polar (e2)
open LibAccFull1Chk (b2t)
open LibAccSymLSem (Sat3 symL)
open LibAccIndep6Sem (six_pos)
open LibAccIndep6Circ (T F dp md_T PW Zs AI dsOf LtL zs_set ai_set len_dsOf lt_dsOf ai_refl)
open LibAccUncSens (len_setB cnt_set)
open LibAccFull1Circ (pb)
open LibAccSymLCirc (gval gval6)

theorem cntW_one : ∀ (ws : List Nat) (x : List Bool) (i : Nat), i < x.length →
    cntW ws (setB x i true) = cntW ws (setB x i false) + wAt ws i
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | w :: ws, _ :: x, 0, _ => Nat.add_comm w (cntW ws x)
  | w :: ws, b :: x, i + 1, h => by
    show cond b (w + cntW ws (setB x i true)) (cntW ws (setB x i true)) =
      cond b (w + cntW ws (setB x i false)) (cntW ws (setB x i false)) + wAt ws i
    rw [cntW_one ws x i (Nat.lt_of_succ_lt_succ h)]
    cases b
    · rfl
    · show w + (cntW ws (setB x i false) + wAt ws i) = w + cntW ws (setB x i false) + wAt ws i; lib_nat

theorem cnt_app : ∀ (A B : List (List Nat × Nat)) (x : List Bool), cntGW (A ++ B) x = cntGW A x + cntGW B x
  | [], B, x => (Nat.zero_add _).symm
  | (ws, c) :: A, B, x => by
    show cond (gW ws c x) (cntGW (A ++ B) x + 1) (cntGW (A ++ B) x) = cond (gW ws c x) (cntGW A x + 1) (cntGW A x) + cntGW B x
    rw [cnt_app A B x]
    cases gW ws c x
    · rfl
    · show cntGW A x + cntGW B x + 1 = cntGW A x + 1 + cntGW B x; lib_nat

/-- Large gates (weights ws, constant c) with their common weight w on the chosen positions. -/
def gatesOf : List (List Nat × Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | (ws, c, _) :: L => (ws, c) :: gatesOf L

/-- Every large gate reads position p with its weight w. -/
def HdW : List (List Nat × Nat × Nat) → Nat → Prop
  | [], _ => True
  | (ws, _, w) :: L, p => wAt ws p = w ∧ HdW L p

def EqW (L : List (List Nat × Nat × Nat)) : List Nat → Prop
  | [] => True
  | p :: ps => HdW L p ∧ EqW L ps

/-- Large gates on, as a function of m (= count + 5 * count at x0). -/
def Hx : List (List Nat × Nat × Nat) → List Bool → Nat → Nat
  | [], _, _ => 0
  | (ws, c, w) :: L, x0, m => Hx L x0 m + cond (gval (cntW ws x0 + c + w * m)) 1 0

/-- y differs from x0 only on positions where every large gate has its common weight. -/
def Lin : List (List Nat × Nat × Nat) → List Bool → List Bool → Prop
  | [], _, _ => True
  | (ws, _, w) :: L, x0, y => cntW ws y + w * cntB x0 = cntW ws x0 + w * cntB y ∧ Lin L x0 y

theorem Hx6 : ∀ (L : List (List Nat × Nat × Nat)) (x0 : List Bool) (m : Nat), Hx L x0 (m + 6) = Hx L x0 m
  | [], _, _ => rfl
  | (ws, c, w) :: L, x0, m => by
    show Hx L x0 (m + 6) + cond (gval (cntW ws x0 + c + w * (m + 6))) 1 0 = Hx L x0 m + cond (gval (cntW ws x0 + c + w * m)) 1 0
    rw [Hx6 L x0 m, show cntW ws x0 + c + w * (m + 6) = (cntW ws x0 + c + w * m) + 6 * w by lib_nat, gval6]

theorem cntL : ∀ (L : List (List Nat × Nat × Nat)) (x0 y : List Bool), Lin L x0 y →
    cntGW (gatesOf L) y = Hx L x0 (cntB y + 5 * cntB x0)
  | [], _, _, _ => rfl
  | (ws, c, w) :: L, x0, y, h => by
    show cond (gW ws c y) (cntGW (gatesOf L) y + 1) (cntGW (gatesOf L) y) =
      Hx L x0 (cntB y + 5 * cntB x0) + cond (gval (cntW ws x0 + c + w * (cntB y + 5 * cntB x0))) 1 0
    have e : cntW ws x0 + c + w * (cntB y + 5 * cntB x0) = (cntW ws y + c) + 6 * (w * cntB x0) := by
      have h1 := h.1
      generalize cntW ws x0 = a at *
      generalize cntW ws y = b at *
      generalize cntB y = t at *
      generalize cntB x0 = t0 at *
      rw [show a + c + w * (t + 5 * t0) = (a + w * t) + c + 5 * (w * t0) by lib_nat, ← h1]
      lib_nat
    have g : gW ws c y = gval (cntW ws x0 + c + w * (cntB y + 5 * cntB x0)) := by
      rw [e, gval6]; rfl
    rw [g, cntL L x0 y h.2]
    cases gval (cntW ws x0 + c + w * (cntB y + 5 * cntB x0))
    · rfl
    · rfl

theorem lin_set (x0 : List Bool) (p : Nat) : ∀ (L : List (List Nat × Nat × Nat)) (y : List Bool), HdW L p →
    setB y p false = y → p < y.length → Lin L x0 y → Lin L x0 (setB y p true)
  | [], _, _, _, _, _ => trivial
  | (ws, c, w) :: L, y, hw, hy, hp, h => by
    refine ⟨?_, lin_set x0 p L y hw.2 hy hp h.2⟩
    have e1 := cntW_one ws y p hp
    have e2 := cnt_set y p hp
    rw [hy] at e1 e2
    rw [e1, e2, hw.1]
    have h1 := h.1
    generalize cntW ws y = b at *
    generalize cntW ws x0 = a at *
    generalize cntB y = t at *
    generalize cntB x0 = t0 at *
    rw [show b + w + w * t0 = (b + w * t0) + w by lib_nat, h1]
    lib_nat

theorem lin_refl : ∀ (L : List (List Nat × Nat × Nat)) (x0 : List Bool), Lin L x0 x0
  | [], _ => trivial
  | (_, _, _) :: L, x0 => ⟨rfl, lin_refl L x0⟩

/-- All subsets of ps from y with count c, with the symmetric large gates added. -/
def SatXH (G : List (List Nat × Nat)) (H : Nat → Nat) (ψ : Nat → Bool) : List Nat → List Bool → Nat → Prop
  | [], y, c => ψ (md 6 (cntGW G y + H c)) = b2t c
  | p :: ps, y, c => SatXH G H ψ ps (setB y p false) c ∧ SatXH G H ψ ps (setB y p true) (c + 1)

theorem convH (G : List (List Nat × Nat)) (H : Nat → Nat) (ψ : Nat → Bool) (x0 : List Bool) :
    ∀ (ps : List Nat) (y : List Bool) (v c : Nat), PW G ps → Zs y ps → AI G x0 y ps →
      md 6 v = md 6 (cntGW G y) → SatXH G H ψ ps y c → Sat3 H ψ (dsOf G x0 ps) v c
  | [], y, v, c, _, _, _, hv, h => by
    show ψ (md 6 (v + H c)) = b2t c
    rw [← md_add_l six_pos, hv, md_add_l six_pos]; exact h
  | p :: ps, y, v, c, hp, hz, ha, hv, h => by
    have h0 := h.1
    rw [hz.1] at h0
    refine ⟨convH G H ψ x0 ps y v c hp.2 hz.2 ha.2 hv h0, ?_⟩
    refine convH G H ψ x0 ps (setB y p true) (v + dp G x0 p) (c + 1) hp.2 (zs_set G p true ps y hp.1 hz.2)
      (ai_set G x0 p true y hz.1 ps hp.1 ha.2) ?_ h.2
    have m := md_T G p x0 y ha.1
    unfold T F at m
    rw [hz.1] at m
    rw [m, ← md_add_l six_pos, hv, md_add_l six_pos]


theorem satXH_hc (G : List (List Nat × Nat)) (L : List (List Nat × Nat × Nat)) (ψ : Nat → Bool) (n : Nat) (x0 : List Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW (gatesOf L ++ G) x)) = e2 x) :
    ∀ (ps : List Nat) (y : List Bool), PW G ps → EqW L ps → y.length = n → Zs y ps → LtL n ps → Lin L x0 y →
      SatXH G (fun t => Hx L x0 (t + 5 * cntB x0)) ψ ps y (cntB y)
  | [], y, _, _, hy, _, _, hlin => by
    show ψ (md 6 (cntGW G y + Hx L x0 (cntB y + 5 * cntB x0))) = b2t (cntB y)
    rw [← cntL L x0 y hlin, Nat.add_comm, ← cnt_app, hc y hy]; exact pb (cntB y)
  | p :: ps, y, hp, he, hy, hz, hl, hlin => by
    refine ⟨?_, ?_⟩
    · rw [hz.1]; exact satXH_hc G L ψ n x0 hc ps y hp.2 he.2 hy hz.2 hl.2 hlin
    · have e := cnt_set y p (by rw [hy]; exact hl.1)
      rw [hz.1] at e
      rw [← e]
      exact satXH_hc G L ψ n x0 hc ps (setB y p true) hp.2 he.2 (by rw [len_setB]; exact hy)
        (zs_set G p true ps y hp.1 hz.2) hl.2 (lin_set x0 p L y he.1 hz.1 (by rw [hy]; exact hl.1) hlin)

/-- **typeL_circ.** A depth-2 circuit of standard MOD_6 gates made of large gates L (any weights) plus gates G, with
    a top reading the number of gates on modulo 6 and computing the second count bit, has no eleven positions below n,
    pairwise distinct, pairwise read by no common gate of G, on which every large gate has one common weight, at
    which some input x0 is 0. -/
theorem typeL_circ (n : Nat) (L : List (List Nat × Nat × Nat)) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW (gatesOf L ++ G) x)) = e2 x)
    (x0 : List Bool) (hx : x0.length = n) (ps : List Nat) (hl : ps.length = 11) (hp : PW G ps) (he : EqW L ps)
    (hz : Zs x0 ps) (hlt : LtL n ps) : False :=
  symL (fun t => Hx L x0 (t + 5 * cntB x0)) (fun t => by rw [show t + 6 + 5 * cntB x0 = (t + 5 * cntB x0) + 6 by lib_nat, Hx6])
    ψ (dsOf G x0 ps) (by rw [len_dsOf]; exact hl) (lt_dsOf G x0 ps) (cntGW G x0) (cntB x0)
    (convH G _ ψ x0 ps x0 (cntGW G x0) (cntB x0) hp hz (ai_refl G x0 ps) rfl
      (satXH_hc G L ψ n x0 hc ps x0 hp he hx hz hlt (lin_refl L x0)))

end LibAccTypeL

#print axioms LibAccTypeL.cntW_one
#print axioms LibAccTypeL.cnt_app
#print axioms LibAccTypeL.Hx6
#print axioms LibAccTypeL.cntL
#print axioms LibAccTypeL.lin_set
#print axioms LibAccTypeL.lin_refl
#print axioms LibAccTypeL.convH
#print axioms LibAccTypeL.satXH_hc
#print axioms LibAccTypeL.typeL_circ
