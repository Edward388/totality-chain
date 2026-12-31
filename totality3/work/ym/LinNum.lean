/-
  ym/LinNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15cz): **the curvature of a configuration is absorbed by a shift of the point of the grid**.
  A function of the numbers x_l, l < n, is linear if it is Σ_l b_l x_l.
    ln_at, ln_a, ln_c, …   the numbers, sums and multiples of linear functions are linear
    lh_mr, lh_ml, lh_cj    products of a linear quaternion with a constant quaternion and its conjugates are linear
    lh_lq                  so the curl of ym/FixBase of linear coordinates is linear
    curv                   **if F(x) = Σ_q |L_q x|² + R(x) has positive pivots, R ≥ 0 and the L_q are linear quaternions, then for all quaternions f_q there is σ with
                               F(x + σ) ≤ Σ_q |L_q x + f_q|² + R(x) for all x**
  With f_q = P_q − 1, the plaquettes of a configuration which is not flat, this is the form which ym/BaseCrv gives.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SqDone
import ym.BaseCrv
import ym.BoxPiv

namespace LinNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain QBinom UVRec TwistGap SheetSum RectStokes FlatStep
open PivAdd (PD)
open PivFun (Is su)
open ModeSum (su_ext su_add su_mul)
open BoxPiv (pick pick_t pick_f)
open GaussSum (sm)
open FixBase (lq z0)

/-- a linear function of the first n numbers -/
def Ln (n : Nat) (f : (Nat → Q) → Q) : Prop := ∃ b : Nat → Q, ∀ x, f x = su n (fun l => ratR.mul (b l) (x l))

theorem ln_e (n : Nat) (f g : (Nat → Q) → Q) (h : Ln n f) (e : ∀ x, g x = f x) : Ln n g := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun x => (e x).trans (hb x)⟩

theorem ln_0 (n : Nat) : Ln n (fun _ => ratR.zero) := ⟨fun _ => ratR.zero, fun x => by
  show ratR.zero = su n (fun l => ratR.mul ratR.zero (x l))
  rw [su_mul]
  generalize su n x = t
  lib_ring⟩

theorem ln_a (n : Nat) (f g : (Nat → Q) → Q) (hf : Ln n f) (hg : Ln n g) : Ln n (fun x => ratR.add (f x) (g x)) := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun l => ratR.add (b l) (c l), fun x => ?_⟩
  dsimp only
  rw [hb, hc, ← su_add]
  refine su_ext n _ _ (fun l _ => ?_)
  lib_ring

theorem ln_c (n : Nat) (c : Q) (f : (Nat → Q) → Q) (hf : Ln n f) : Ln n (fun x => ratR.mul c (f x)) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨fun l => ratR.mul c (b l), fun x => ?_⟩
  dsimp only
  rw [hb, ← su_mul]
  refine su_ext n _ _ (fun l _ => ?_)
  lib_ring

theorem ln_g (n : Nat) (f : (Nat → Q) → Q) (hf : Ln n f) : Ln n (fun x => ratR.neg (f x)) :=
  ln_e n _ _ (ln_c n (ratR.neg ratR.one) f hf) (fun x => by
    generalize f x = t
    lib_ring)

/-- **a number of the point** -/
theorem ln_at (l : Nat) : ∀ n, l < n → Ln n (fun x => x l) := by
  intro n
  induction n with
  | zero => exact fun h => absurd h (Nat.not_lt_zero l)
  | succ n ih =>
    intro h
    cases Nat.lt_or_ge l n with
    | inl q =>
      obtain ⟨b, hb⟩ := ih q
      have hx : ∀ x : Nat → Q, su n (fun i => ratR.mul (b i) (x i)) = x l := fun x => (hb x).symm
      refine ⟨fun i => pick (b i) ratR.zero (Nat.decLt i n), fun x => ?_⟩
      show x l = ratR.add (ratR.mul (pick (b n) ratR.zero (Nat.decLt n n)) (x n)) (su n (fun i => ratR.mul (pick (b i) ratR.zero (Nat.decLt i n)) (x i)))
      rw [pick_f _ _ (Nat.lt_irrefl n), su_ext n (fun i => ratR.mul (pick (b i) ratR.zero (Nat.decLt i n)) (x i)) (fun i => ratR.mul (b i) (x i)) (fun i hi => congrArg (fun t => ratR.mul t (x i)) (pick_t _ _ hi _)), hx x]
      generalize x l = u
      generalize x n = v
      lib_ring
    | inr q =>
      have e : l = n := Nat.le_antisymm (Nat.le_of_lt_succ h) q
      subst e
      refine ⟨fun i => pick ratR.zero ratR.one (Nat.decLt i l), fun x => ?_⟩
      show x l = ratR.add (ratR.mul (pick ratR.zero ratR.one (Nat.decLt l l)) (x l)) (su l (fun i => ratR.mul (pick ratR.zero ratR.one (Nat.decLt i l)) (x i)))
      rw [pick_f _ _ (Nat.lt_irrefl l), su_ext l (fun i => ratR.mul (pick ratR.zero ratR.one (Nat.decLt i l)) (x i)) (fun i => ratR.mul ratR.zero (x i)) (fun i hi => congrArg (fun t => ratR.mul t (x i)) (pick_t _ _ hi _)), su_mul]
      generalize su l x = u
      generalize x l = v
      lib_ring

/-- a linear quaternion -/
def LH (n : Nat) (f : (Nat → Q) → H4 Q) : Prop := Ln n (fun x => (f x).w) ∧ Ln n (fun x => (f x).v.x) ∧ Ln n (fun x => (f x).v.y) ∧ Ln n (fun x => (f x).v.z)

theorem ln_4 (n : Nat) (f : (Nat → Q) → H4 Q) (h : LH n f) (a b c d : Q) : Ln n (fun x => ratR.add (ratR.mul a (f x).w) (ratR.add (ratR.mul b (f x).v.x) (ratR.add (ratR.mul c (f x).v.y) (ratR.mul d (f x).v.z)))) :=
  ln_a n _ _ (ln_c n a _ h.1) (ln_a n _ _ (ln_c n b _ h.2.1) (ln_a n _ _ (ln_c n c _ h.2.2.1) (ln_c n d _ h.2.2.2)))

theorem lh_0 (n : Nat) : LH n (fun _ => z0 ratR) := ⟨ln_0 n, ln_0 n, ln_0 n, ln_0 n⟩
theorem lh_a (n : Nat) (f g : (Nat → Q) → H4 Q) (hf : LH n f) (hg : LH n g) : LH n (fun x => qa ratR (f x) (g x)) :=
  ⟨ln_a n _ _ hf.1 hg.1, ln_a n _ _ hf.2.1 hg.2.1, ln_a n _ _ hf.2.2.1 hg.2.2.1, ln_a n _ _ hf.2.2.2 hg.2.2.2⟩
theorem lh_qc (n : Nat) (f : (Nat → Q) → H4 Q) (hf : LH n f) : LH n (fun x => qc ratR (f x)) :=
  ⟨hf.1, ln_g n _ hf.2.1, ln_g n _ hf.2.2.1, ln_g n _ hf.2.2.2⟩

/-- a constant on the left -/
theorem lh_ml (n : Nat) (c : H4 Q) (f : (Nat → Q) → H4 Q) (h : LH n f) : LH n (fun x => qm ratR c (f x)) := by
  cases c with | mk c0 c =>
  cases c with | mk c1 c2 c3 =>
  exact ⟨ln_e n _ _ (ln_4 n f h (c0) (ratR.neg c1) (ratR.neg c2) (ratR.neg c3)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring),
    ln_e n _ _ (ln_4 n f h (c1) (c0) (ratR.neg c3) (c2)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring),
    ln_e n _ _ (ln_4 n f h (c2) (c3) (c0) (ratR.neg c1)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring),
    ln_e n _ _ (ln_4 n f h (c3) (ratR.neg c2) (c1) (c0)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring)⟩

/-- a constant on the right -/
theorem lh_mr (n : Nat) (c : H4 Q) (f : (Nat → Q) → H4 Q) (h : LH n f) : LH n (fun x => qm ratR (f x) c) := by
  cases c with | mk c0 c =>
  cases c with | mk c1 c2 c3 =>
  exact ⟨ln_e n _ _ (ln_4 n f h (c0) (ratR.neg c1) (ratR.neg c2) (ratR.neg c3)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring),
    ln_e n _ _ (ln_4 n f h (c1) (c0) (c3) (ratR.neg c2)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring),
    ln_e n _ _ (ln_4 n f h (c2) (ratR.neg c3) (c0) (c1)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring),
    ln_e n _ _ (ln_4 n f h (c3) (c2) (ratR.neg c1) (c0)) (fun x => by
    dsimp only [qm, dot, cr, sc, ad]
    generalize f x = y
    cases y with | mk y0 y =>
    cases y
    dsimp only
    lib_ring)⟩

theorem lh_cj (n : Nat) (c : H4 Q) (f : (Nat → Q) → H4 Q) (h : LH n f) : LH n (fun x => cj ratR c (f x)) :=
  lh_mr n _ _ (lh_ml n c f h)

/-- **the curl of linear coordinates** -/
theorem lh_lq {A : Type} (n : Nat) (t : A → H4 Q) (l : (Nat → Q) → A → H4 Q) (h : ∀ a, LH n (fun x => l x a)) (q : A × A × A × A) : LH n (fun x => lq ratR t (l x) q) :=
  lh_a n _ _ (lh_a n _ _ (lh_a n _ _ (lh_a n _ _ (lh_0 n) (lh_cj n _ _ (h _))) (lh_cj n _ _ (h _))) (lh_cj n _ _ (lh_qc n _ (h _)))) (lh_cj n _ _ (lh_qc n _ (h _)))

/-! ## the four components -/

/-- a component -/
def co : Nat → H4 Q → Q
  | 0, x => x.w
  | 1, x => x.v.x
  | 2, x => x.v.y
  | _ + 3, x => x.v.z

theorem ln_co (n : Nat) (f : (Nat → Q) → H4 Q) (h : LH n f) : ∀ i, Ln n (fun x => co i (f x))
  | 0 => h.1
  | 1 => h.2.1
  | 2 => h.2.2.1
  | _ + 3 => h.2.2.2

section
variable {A : Type}

/-- the list of the components -/
def ex4 : List A → List (A × Nat)
  | [] => []
  | q :: P => (q, 0) :: (q, 1) :: (q, 2) :: (q, 3) :: ex4 P

theorem sm_4 (g : A → H4 Q) : ∀ P : List A, sm ratR (fun a : A × Nat => ratR.mul (co a.2 (g a.1)) (co a.2 (g a.1))) (ex4 P) = sm ratR (fun q => qn ratR (g q)) P
  | [] => rfl
  | q :: P => by
    show ratR.add (ratR.mul (g q).w (g q).w) (ratR.add (ratR.mul (g q).v.x (g q).v.x) (ratR.add (ratR.mul (g q).v.y (g q).v.y) (ratR.add (ratR.mul (g q).v.z (g q).v.z) (sm ratR (fun a : A × Nat => ratR.mul (co a.2 (g a.1)) (co a.2 (g a.1))) (ex4 P))))) =
      ratR.add (qn ratR (g q)) (sm ratR (fun q => qn ratR (g q)) P)
    rw [sm_4 g P]
    generalize sm ratR (fun q => qn ratR (g q)) P = t
    dsimp only [qn, nr, dot]
    lib_ring

theorem co_a (x y : H4 Q) : ∀ i, co i (qa ratR x y) = ratR.add (co i x) (co i y)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem ln_sm (n : Nat) (L : A → (Nat → Q) → Q) (h : ∀ a, Ln n (L a)) (f : A → Q) : ∀ P : List A, Ln n (fun x => sm ratR (fun a => ratR.mul (f a) (L a x)) P)
  | [] => ln_0 n
  | a :: P => ln_a n _ _ (ln_c n (f a) _ (h a)) (ln_sm n L h f P)

theorem sm_e (f g : A → Q) (h : ∀ a, f a = g a) : ∀ P : List A, sm ratR f P = sm ratR g P
  | [] => rfl
  | a :: P => by
    show ratR.add (f a) (sm ratR f P) = ratR.add (g a) (sm ratR g P)
    rw [h a, sm_e f g h P]

/-- **the curvature is absorbed** -/
theorem curv (n : Nat) (D : PD n) (F R : (Nat → Q) → Q) (h : Is n D F) (P : List A) (L : A → (Nat → Q) → H4 Q) (hL : ∀ a, LH n (L a)) (f : A → H4 Q)
    (hF : ∀ x, F x = ratR.add (sm ratR (fun a => qn ratR (L a x)) P) (R x)) (R0 : ∀ x, ratO.le ratR.zero (R x)) :
    ∃ σ : Nat → Q, ∀ x : Nat → Q, ratO.le (F (fun l => ratR.add (x l) (σ l))) (ratR.add (sm ratR (fun a => qn ratR (qa ratR (L a x) (f a))) P) (R x)) := by
  obtain ⟨b, hb⟩ := ln_sm n (fun (a : A × Nat) x => co a.2 (L a.1 x)) (fun a => ln_co n _ (hL a.1) a.2) (fun a => co a.2 (f a.1)) (ex4 P)
  obtain ⟨σ, hσ⟩ := SqDone.done n D F R h (ex4 P) (fun a x => co a.2 (L a.1 x)) (fun a => co a.2 (f a.1))
    (fun x => (hF x).trans (congrArg (fun t => ratR.add t (R x)) (sm_4 (fun a => L a x) P).symm)) R0 b hb
  refine ⟨σ, fun x => ?_⟩
  have q := hσ x
  have e : sm ratR (fun a : A × Nat => ratR.mul (ratR.add (co a.2 (L a.1 x)) (co a.2 (f a.1))) (ratR.add (co a.2 (L a.1 x)) (co a.2 (f a.1)))) (ex4 P) = sm ratR (fun a => qn ratR (qa ratR (L a x) (f a))) P := by
    refine Eq.trans (sm_e _ _ (fun a => ?_) (ex4 P)) (sm_4 (fun a => qa ratR (L a x) (f a)) P)
    rw [co_a]
  rw [e] at q
  exact q
end

end LinNum
#print axioms LinNum.ln_e
#print axioms LinNum.ln_0
#print axioms LinNum.ln_a
#print axioms LinNum.ln_c
#print axioms LinNum.ln_g
#print axioms LinNum.ln_at
#print axioms LinNum.ln_4
#print axioms LinNum.lh_0
#print axioms LinNum.lh_a
#print axioms LinNum.lh_qc
#print axioms LinNum.lh_ml
#print axioms LinNum.lh_mr
#print axioms LinNum.lh_cj
#print axioms LinNum.lh_lq
#print axioms LinNum.ln_co
#print axioms LinNum.sm_4
#print axioms LinNum.co_a
#print axioms LinNum.ln_sm
#print axioms LinNum.sm_e
#print axioms LinNum.curv
