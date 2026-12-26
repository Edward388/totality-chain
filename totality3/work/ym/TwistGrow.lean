/-
  ym/TwistGrow — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the growth of the ratio of one twist, with a gain of any polynomial order.
  Q k = Zq/Z0 on the box k, the ratio of the partition functions with and without the flux of the plane (0,3).
    Ql           Q k ≥ c, written without division, in the limit of the order of truncation
    QGain κ p r  the step statement: from some box on (it may depend on the coupling), Q k ≥ c with c ≤ r gives Q (k + 1) ≥ c + κ c^p
    ql_reach     **such a gain brings Q to the level r after finitely many steps, for every κ > 0 and every p**
    QLink r      Q k ≥ r on one large box gives the condition One of ym/ClosedOne
    one_of       **QGain and QLink give OneCell**;  sym_one for the symmetric boxes
  Why this ratio: a flux through one plane has classical action 0 for SU(2), so no factor exp(−const · β) appears in Q, and since p is
  free the exponent of c does not have to be exact, in contrast to ym/StepLaw.  By a count of the modes Q is of the order β^(−3/2),
  up to a logarithm, at weak coupling, while for U(1) half a flux has positive action and Q does not grow (estimates, not used here).
  Status: QGain and QLink are not proved here.  QLink asks for a bound of the states without flux from the flux ratio, and it is not
  known here to be easier than the mass gap.  Lean 4 core only, no axioms.
-/
import ym.GainLoss

namespace TwistGrow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)
open LinkIntegral (pwR)
open GainBox (qb qb_big)

/-! ## powers -/

theorem pw_nn (x : Q) (h : ratO.le ratR.zero x) : ∀ p, ratO.le ratR.zero (pwR ratR x p)
  | 0 => one_nn
  | p + 1 => ratO.mul_nonneg _ _ (pw_nn x h p) h

theorem pw_up (x y : Q) (hx : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ p, ratO.le (pwR ratR x p) (pwR ratR y p)
  | 0 => ratO.le_refl _
  | p + 1 => by
    have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (pw_up x y hx h p)) (ratO.le_trans _ _ _ hx h)
    have b := ratO.mul_nonneg _ _ (pw_nn x hx p) (UVRec.to_sub ratR ratO _ _ h)
    show ratO.le (ratR.mul (pwR ratR x p) x) (ratR.mul (pwR ratR y p) y)
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a b) ?_
    generalize pwR ratR x p = u
    generalize pwR ratR y p = v
    lib_ring

theorem pw_ps (x : Q) (h : Pos ratR ratO x) : ∀ p, Pos ratR ratO (pwR ratR x p)
  | 0 => one_pos
  | p + 1 => ⟨ratO.mul_nonneg _ _ (pw_ps x h p).1 h.1, GainLoss.pos_ne _ _ (pw_ps x h p) h⟩

/-! ## the ratio of one twist -/

section
variable (B : Nat → St) (hB : ∀ k, 1 ≤ k → Big (B k))

/-- the ratio of one twist on the box k is at least c -/
def Ql (g : Q) (k : Nat) (c : Q) : Prop := Le (cm c (PF (B k) F0 (b2 g))) (PF (B k) Fq (b2 g))

include hB in
theorem ql_mono (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) (c c' : Q) (h : ratO.le c' c) (f : Ql B g k c) : Ql B g k c' :=
  le_tran _ _ _ (cm_mono _ _ h _ (pf_nb _ (hB k hk) F0 (b2 g) (b2_nn g hg))) f

include hB in
/-- a positive lower bound on every box -/
theorem ql_base (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) : ∃ c, Pos ratR ratO c ∧ Ql B g k c := by
  obtain ⟨M, M0, hM⟩ := (pf_nb _ (hB k hk) F0 (b2 g) (b2_nn g hg)).bd
  obtain ⟨e, he, e1⟩ := part (ratR.add ratR.one M) ratR.one (pos_add _ _ one_pos M0) one_pos
  refine ⟨e, he, le_of _ _ (fun m => ?_)⟩
  have z := zn_low _ (hB k hk) (TwistBox.sg Fq) (b2 g) m
  have a := ratO.mul_nonneg _ _ he.1 (UVRec.to_sub ratR ratO _ _ (hM m).1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a he.1) (UVRec.to_sub ratR ratO _ _ z)) (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.add _ e) (ratR.add (PF (B k) Fq (b2 g) m) (ratR.neg ratR.one)) = ratR.add (PF (B k) Fq (b2 g) m) (ratR.neg (ratR.mul e (PF (B k) F0 (b2 g) m)))
  rw [← e1]
  lib_ring

/-- the gain at one coupling from the box k0 on -/
def QAt (κ : Q) (p : Nat) (r g : Q) (k0 : Nat) : Prop := ∀ k, k0 ≤ k → ∀ c : Q, ratO.le ratR.zero c → ratO.le c r →
  Ql B g k c → Ql B g (k + 1) (ratR.add c (ratR.mul κ (pwR ratR c p)))
/-- **the gain of the ratio of one twist (open for the boxes used here)** -/
def QGain (κ : Q) (p : Nat) (r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, QAt B κ p r g k0
/-- **the link from the ratio of one twist to the condition One (open for the boxes used here)** -/
def QLink (r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k, k0 ≤ k → Ql B g k r → ∃ k' n, sd n = 2 ^ k' ∧ One g n

include hB in
/-- every step adds at least κ c^p, c the ratio of the first box -/
theorem ql_grow (κ : Q) (p : Nat) (r : Q) (k0 : Nat) (hκ : ratO.le ratR.zero κ) (h1 : 1 ≤ k0) (g : Q) (hg : ratO.le ratR.zero g) (G : QAt B κ p r g k0)
    (c : Q) (hc : ratO.le ratR.zero c) (f : Ql B g k0 c) : ∀ n, (∃ k, k0 ≤ k ∧ Ql B g k r) ∨ Ql B g (k0 + n) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ (pwR ratR c p))))
  | 0 => Or.inr (ql_mono B hB g hg k0 h1 c _ (R2aAbs.leq ratR ratO _ _ (by
    show ratR.add c (ratR.mul ratR.zero (ratR.mul κ (pwR ratR c p))) = c
    lib_ring)) f)
  | n + 1 => by
    cases ql_grow κ p r k0 hκ h1 g hg G c hc f n with
    | inl h => exact Or.inl h
    | inr h =>
      have hk : k0 ≤ k0 + n := Nat.le_add_right k0 n
      have x0 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn n) (ratO.mul_nonneg _ _ hκ (pw_nn c hc p))
      have d0 := LimLe.add_nn _ _ hc x0
      cases ratO.le_total (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ (pwR ratR c p)))) r with
      | inl a =>
        refine Or.inr (ql_mono B hB g hg (k0 + n + 1) (Nat.le_trans h1 (Nat.le_trans hk (Nat.le_succ _))) _ _ ?_ (G (k0 + n) hk _ d0 a h))
        have m := ratO.mul_nonneg _ _ hκ (UVRec.to_sub ratR ratO _ _ (pw_up c _ hc (le_l c _ x0) p))
        refine UVRec.of_cert ratR ratO _ _ _ m ?_
        generalize pwR ratR (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ (pwR ratR c p)))) p = v
        show ratR.add _ (ratR.neg (ratR.add c (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul κ (pwR ratR c p))))) = _
        generalize pwR ratR c p = u
        generalize cN ratR n = q
        lib_ring
      | inr a => exact Or.inl ⟨k0 + n, hk, ql_mono B hB g hg (k0 + n) (Nat.le_trans h1 hk) _ _ a h⟩

include hB in
/-- **the level r is reached at every coupling** -/
theorem ql_reach (κ : Q) (p : Nat) (r : Q) (k0 : Nat) (hκ : Pos ratR ratO κ) (h1 : 1 ≤ k0) (g : Q) (hg : ratO.le ratR.zero g) (G : QAt B κ p r g k0) :
    ∃ k, k0 ≤ k ∧ Ql B g k r := by
  obtain ⟨c, hc, f⟩ := ql_base B hB g hg k0 h1
  have pc := pw_ps c hc p
  obtain ⟨n, hn⟩ := UpperRat.harchQ (ratR.mul κ (pwR ratR c p)) r (ratO.mul_nonneg _ _ hκ.1 pc.1) (GainLoss.pos_ne _ _ hκ pc)
  cases ql_grow B hB κ p r k0 hκ.1 h1 g hg G c hc.1 f n with
  | inl h => exact h
  | inr h =>
    refine ⟨k0 + n, Nat.le_add_right k0 n, ql_mono B hB g hg (k0 + n) (Nat.le_trans h1 (Nat.le_add_right k0 n)) _ _ ?_ h⟩
    cases ratO.le_total r (ratR.mul (cN ratR n) (ratR.mul κ (pwR ratR c p))) with
    | inl a => exact ratO.le_trans _ _ _ a (le_r _ _ hc.1)
    | inr a => exact absurd a hn

include hB in
/-- **the gain and the link give OneCell** -/
theorem one_of (κ : Q) (p : Nat) (r : Q) (hκ : Pos ratR ratO κ) (G : QGain B κ p r) (H : QLink B r) : OneCell := fun g hg => by
  obtain ⟨k0, hG⟩ := G g hg
  obtain ⟨k1, hH⟩ := H g hg
  obtain ⟨k, hk, f⟩ := ql_reach B hB κ p r (k0 + k1 + 1) hκ (Nat.succ_le_succ (Nat.zero_le _)) g hg
    (fun k h => hG k (Nat.le_trans (Nat.le_trans (Nat.le_add_right k0 k1) (Nat.le_succ _)) h))
  exact hH k (Nat.le_trans (Nat.le_trans (Nat.le_add_left k1 k0) (Nat.le_succ _)) hk) f

end

theorem sym_one (κ : Q) (p : Nat) (r : Q) (hκ : Pos ratR ratO κ) (G : QGain qb κ p r) (H : QLink qb r) : OneCell := one_of qb qb_big κ p r hκ G H

end TwistGrow

#print axioms TwistGrow.pw_up
#print axioms TwistGrow.ql_base
#print axioms TwistGrow.ql_grow
#print axioms TwistGrow.ql_reach
#print axioms TwistGrow.one_of
#print axioms TwistGrow.sym_one
