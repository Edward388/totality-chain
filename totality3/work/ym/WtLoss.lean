/-
  ym/WtLoss — T45, CL1-b3 (Band0, region of BandP, step 47m-15en): **the comparison of two boxes by weighted averages over cells**.
  This replaces ym/CellRep, whose hypotheses cannot hold together for the lattice.  A cell a has a function g_a, a number J ≥ 0 and a cell c of the second box with a function g'_c.
    mx, sm_b   the largest number of a list, and a bound of a sum over a list
    loss       **(R ∫f)² κ₂ V' ≤ 4 K² κ₁² V² (2 R' ∫f')**, when on every cell g Sg(f) ≤ (κ₁ J + r) g + e and κ₂ J² g' ≤ g' Sg(f') + κ₂ J² δ, the weights of the grid sum to at least R near a cell and to at most R' everywhere, and the errors are at most half of R ∫f
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.WtAve
import ym.CellRep
import ym.GridIt

namespace WtLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum (sm)
open SU2Char (cN)
open CubeMono (I)
open GridAve (Sg I_nn)
open GridIt (mm)

theorem mn {a b : Q} (h : ratO.le ratR.zero a) (k : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.mul a b) := ratO.mul_nonneg _ _ h k
theorem an {a b : Q} (h : ratO.le ratR.zero a) (k : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := nn_add ratR ratO _ _ h k
theorem sb {a b : Q} (h : ratO.le a b) : ratO.le ratR.zero (ratR.add b (ratR.neg a)) := to_sub ratR ratO _ _ h

/-- **the largest number of a list** -/
theorem mx {A : Type} (j : A → Q) : ∀ C : List A, C = [] ∨ ∃ a, a ∈ C ∧ ∀ b, b ∈ C → ratO.le (j b) (j a)
  | [] => Or.inl rfl
  | a :: C => Or.inr (by
    cases mx j C with
    | inl h =>
      subst h
      exact ⟨a, List.Mem.head _, fun b hb => by
        cases hb with
        | head => exact ratO.le_refl _
        | tail _ k => exact nomatch k⟩
    | inr h =>
      obtain ⟨c, hc, k⟩ := h
      cases ratO.le_total (j c) (j a) with
      | inl q => exact ⟨a, List.Mem.head _, fun b hb => by
          cases hb with
          | head => exact ratO.le_refl _
          | tail _ t => exact ratO.le_trans _ _ _ (k b t) q⟩
      | inr q => exact ⟨c, List.Mem.tail _ hc, fun b hb => by
          cases hb with
          | head => exact q
          | tail _ t => exact k b t⟩)

/-- a bound of a sum -/
theorem sm_b {A : Type} (F : A → Q) (B : Q) (B0 : ratO.le ratR.zero B) : ∀ (C : List A) (K : Nat), C.length ≤ K → (∀ a, a ∈ C → ratO.le (F a) B) → ratO.le (sm ratR F C) (ratR.mul (cN ratR K) B)
  | [], K, _, _ => mn (CellRep.cn K) B0
  | a :: C, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | a :: C, K + 1, h, k => by
    have t := sm_b F B B0 C K (Nat.le_of_succ_le_succ h) (fun b hb => k b (List.Mem.tail _ hb))
    show ratO.le (ratR.add (F a) (sm ratR F C)) (ratR.mul (ratR.add ratR.one (cN ratR K)) B)
    refine of_cert ratR ratO _ _ _ (an (sb (k a (List.Mem.head _))) (sb t)) ?_
    generalize sm ratR F C = x
    generalize cN ratR K = y
    generalize F a = z
    lib_ring

/-- the data of a cell -/
def Dw {Y Y' T T' P : Type} (l : List Y) (l' : List Y') (tr : T → Y → Y) (tr' : T' → Y' → Y') (f : Y → Q) (f' : Y' → Q) (X : List T) (X' : List T')
    (g : Y → Y → Q) (g' : P → Y' → Q) (κ1 κ2 r e δ : Q) (a : Y) (b : Q × P) : Prop :=
  ratO.le ratR.zero b.1 ∧ (∀ y, y ∈ l → ratO.le (ratR.mul (g a y) (Sg tr f X y)) (ratR.add (ratR.mul (ratR.add (ratR.mul κ1 b.1) r) (g a y)) e)) ∧
    ∀ y, y ∈ l' → ratO.le (ratR.mul (ratR.mul κ2 (ratR.mul b.1 b.1)) (g' b.2 y)) (ratR.add (ratR.mul (g' b.2 y) (Sg tr' f' X' y)) (ratR.mul (ratR.mul κ2 (ratR.mul b.1 b.1)) δ))

/-- the last step in numbers -/
theorem fin (u κ1 κ2 V V' J k F r e r' δ : Q) (u0 : ratO.le ratR.zero u) (a1 : ratO.le ratR.zero κ1) (a2 : ratO.le ratR.zero κ2) (V0 : ratO.le ratR.zero V) (J0 : ratO.le ratR.zero J) (k0 : ratO.le ratR.zero k)
    (h1 : ratO.le u (ratR.add (ratR.mul k (ratR.add (ratR.mul (ratR.add (ratR.mul κ1 J) r) V) e)) r'))
    (h2 : ratO.le (ratR.add (ratR.add (ratR.mul k (ratR.add (ratR.mul r V) e)) r') (ratR.add (ratR.mul k (ratR.add (ratR.mul r V) e)) r')) u)
    (h3 : ratO.le (ratR.mul (ratR.mul κ2 (ratR.mul J J)) V') (ratR.add F (ratR.mul (ratR.mul κ2 (ratR.mul J J)) δ))) (h4 : ratO.le (ratR.add δ δ) V') (hV : ratO.le ratR.zero V') :
    ratO.le (ratR.mul (ratR.mul u u) (ratR.mul κ2 V')) (ratR.mul (ratR.mul (ratR.mul (ratR.add k k) (ratR.add k k)) (ratR.mul (ratR.mul κ1 V) (ratR.mul κ1 V))) (ratR.add F F)) := by
  have U0 := mn (an k0 k0) (mn (mn a1 V0) J0)
  have hu : ratO.le u (ratR.mul (ratR.add k k) (ratR.mul (ratR.mul κ1 V) J)) := by
    have x := sb h1
    refine of_cert ratR ratO _ _ _ (an (an x x) (sb h2)) ?_
    lib_ring
  have q := mm _ _ _ _ u0 U0 hu hu
  have t := sb h3
  have s := mn (mn a2 (mn J0 J0)) (sb h4)
  have c0 := mn (mn (an k0 k0) (an k0 k0)) (mn (mn a1 V0) (mn a1 V0))
  refine of_cert ratR ratO _ _ _ (an (mn (sb q) (mn a2 hV)) (mn c0 (an (an t t) s))) ?_
  lib_ring

/-- **the comparison** -/
theorem loss {Y Y' T T' P : Type} (w : Y → Q) (l : List Y) (w0 : ∀ y, ratO.le ratR.zero (w y)) (w1 : ∀ c : Q, I ratR w l (fun _ => c) = c)
    (w' : Y' → Q) (l' : List Y') (w0' : ∀ y, ratO.le ratR.zero (w' y)) (w1' : ∀ c : Q, I ratR w' l' (fun _ => c) = c) (tr : T → Y → Y) (tr' : T' → Y' → Y')
    (f : Y → Q) (f' : Y' → Q) (X : List T) (X' : List T') (f0 : ∀ y, ratO.le ratR.zero (f y)) (f0' : ∀ y, ratO.le ratR.zero (f' y))
    (p : Y → Bool) (key : Y → Nat) (K : Nat) (hk : ∀ y, key y < K) (g : Y → Y → Q) (gi : Y → T → Y → Q) (g' : P → Y' → Q) (gi' : P → T' → Y' → Q)
    (hx : ∀ a t, t ∈ X → I ratR w l (fun y => ratR.mul (gi a t y) (f y)) = I ratR w l (fun y => ratR.mul (g a y) (f (tr t y))))
    (hx' : ∀ c t, t ∈ X' → I ratR w' l' (fun y => ratR.mul (gi' c t y) (f' y)) = I ratR w' l' (fun y => ratR.mul (g' c y) (f' (tr' t y))))
    (gi0 : ∀ a y, ratO.le ratR.zero (sm ratR (fun t => gi a t y) X))
    (κ1 κ2 r e δ V V' R R' r' : Q) (a1 : ratO.le ratR.zero κ1) (a2 : ratO.le ratR.zero κ2) (r0 : ratO.le ratR.zero r) (e0 : ratO.le ratR.zero e) (r0' : ratO.le ratR.zero r') (R0 : ratO.le ratR.zero R) (R0' : ratO.le ratR.zero R') (V0 : ratO.le ratR.zero V) (δ0 : ratO.le ratR.zero δ)
    (v1 : ∀ a, ratO.le (I ratR w l (g a)) V) (v2 : ∀ c, ratO.le V' (I ratR w' l' (g' c))) (hδ : ratO.le (ratR.add δ δ) V')
    (lo : ∀ a y, p a = true → p y = true → key a = key y → ratO.le R (sm ratR (fun t => gi a t y) X)) (hi : ∀ c y, ratO.le (sm ratR (fun t => gi' c t y) X') R')
    (far : ∀ y, y ∈ l → p y = false → ratO.le (ratR.mul R (f y)) r')
    (hr : ratO.le (ratR.add (ratR.add (ratR.mul (cN ratR K) (ratR.add (ratR.mul r V) e)) r') (ratR.add (ratR.mul (cN ratR K) (ratR.add (ratR.mul r V) e)) r')) (ratR.mul R (I ratR w l f)))
    (H : ∀ a, a ∈ l → p a = true → ∃ b, Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ a b) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul R (I ratR w l f)) (ratR.mul R (I ratR w l f))) (ratR.mul κ2 V'))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add (cN ratR K) (cN ratR K)) (ratR.add (cN ratR K) (cN ratR K))) (ratR.mul (ratR.mul κ1 V) (ratR.mul κ1 V))) (ratR.add (ratR.mul R' (I ratR w' l' f')) (ratR.mul R' (I ratR w' l' f')))) := by
  have k0 := CellRep.cn K
  have V0' := ratO.le_trans _ _ _ (an δ0 δ0) hδ
  have F0 := mn R0' (I_nn w' l' w0' f' (fun y _ => f0' y))
  have u0 := mn R0 (I_nn w l w0 f (fun y _ => f0 y))
  obtain ⟨C, hC, hc⟩ := CellRep.pick l p key (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) K hk H
  have up := WtAve.up w l tr f w0 w1 X (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => g c.1.1) (fun c => gi c.1.1) (fun c => ratR.add (ratR.mul κ1 c.1.2.1) r) e R r' C
    (fun c _ t ht => hx c.1.1 t ht) (fun c _ y hy => c.2.2.2.2.1 y hy) (fun y hy => by
      cases hp : p y with
      | true =>
        obtain ⟨c, h1, h2⟩ := hc y hy hp
        have s := CellRep.sm_1 (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => sm ratR (fun t => gi c.1.1 t y) X) (fun c => gi0 c.1.1 y) C c h1
        have t := ratO.le_trans _ _ _ (lo c.1.1 y c.2.2.1 hp h2) s
        refine of_cert ratR ratO _ _ _ (an (mn (sb t) (f0 y)) r0') ?_
        generalize sm ratR (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => sm ratR (fun t => gi c.1.1 t y) X) C = s
        lib_ring
      | false =>
        have s0 := GaussSum.sm_nn ratR ratO (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => sm ratR (fun t => gi c.1.1 t y) X) C (fun c _ => gi0 c.1.1 y)
        refine of_cert ratR ratO _ _ _ (an (sb (far y hy hp)) (mn s0 (f0 y))) ?_
        generalize sm ratR (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => sm ratR (fun t => gi c.1.1 t y) X) C = s
        lib_ring)
  generalize ratR.mul R (I ratR w l f) = u at hr u0 up ⊢
  cases mx (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => c.1.2.1) C with
  | inl h =>
    subst h
    have q := mn k0 (an (mn r0 V0) e0)
    have z : ratO.le u ratR.zero := by
      change ratO.le u (ratR.add ratR.zero r') at up
      refine of_cert ratR ratO _ _ _ (an (an (sb up) (sb up)) (an (sb hr) (an q q))) ?_
      lib_ring
    have s := mm _ _ _ _ u0 (ratO.le_refl _) z z
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ (ratR.mul (ratR.mul ratR.zero ratR.zero) (ratR.mul κ2 V')) _ (mn (sb s) (mn a2 V0')) (by lib_ring)) (ratO.le_trans _ ratR.zero _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (mn (mn (mn (an k0 k0) (an k0 k0)) (mn (mn a1 V0) (mn a1 V0))) (an F0 F0)))
  | inr h =>
    obtain ⟨c, _, hm⟩ := h
    have J0 := c.2.2.2.1
    have b := sm_b (fun c : CellRep.Ce l p (Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ) => ratR.add (ratR.mul (ratR.add (ratR.mul κ1 c.1.2.1) r) (I ratR w l (g c.1.1))) e) (ratR.add (ratR.mul (ratR.add (ratR.mul κ1 c.1.2.1) r) V) e) (an (mn (an (mn a1 J0) r0) V0) e0) C K hC (fun d hd => by
      have x0 := an (mn a1 d.2.2.2.1) r0
      refine of_cert ratR ratO _ _ _ (an (mn x0 (sb (v1 d.1.1))) (mn (mn a1 (sb (hm d hd))) V0)) ?_
      generalize I ratR w l (g d.1.1) = i
      lib_ring)
    have h1 : ratO.le u (ratR.add (ratR.mul (cN ratR K) (ratR.add (ratR.mul (ratR.add (ratR.mul κ1 c.1.2.1) r) V) e)) r') :=
      ratO.le_trans _ _ _ up (of_cert ratR ratO _ _ _ (sb b) (by
        generalize sm ratR _ C = s
        lib_ring))
    have d := WtAve.dn w' l' tr' f' w0' w1' f0' X' (g' c.1.2.2) (gi' c.1.2.2) (hx' c.1.2.2) R' (ratR.mul κ2 (ratR.mul c.1.2.1 c.1.2.1)) (ratR.mul (ratR.mul κ2 (ratR.mul c.1.2.1 c.1.2.1)) δ) (fun y _ => hi c.1.2.2 y) c.2.2.2.2.2
    have h3 := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (mn a2 (mn J0 J0)) (v2 c.1.2.2)) d
    exact fin u κ1 κ2 V V' c.1.2.1 (cN ratR K) _ r e r' δ u0 a1 a2 V0 J0 k0 h1 hr h3 hδ V0'

end WtLoss
#print axioms WtLoss.mn
#print axioms WtLoss.an
#print axioms WtLoss.sb
#print axioms WtLoss.mx
#print axioms WtLoss.sm_b
#print axioms WtLoss.fin
#print axioms WtLoss.loss
