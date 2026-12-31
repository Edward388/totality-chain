/-
  ym/AffSq — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, part 2): a sum of squares of affine functions of
  finitely many coordinates, with the terms of first order removed.
    Ah       a function of the coordinates with values in the quaternions which is affine and depends on the first n coordinates only
    rep      an affine function is Σ y_i g_i plus its value at 0
    cen      **for finitely many affine f there are numbers c and r ≥ 0 with Σ |f(y)|² = Σ |f(y + c) − f(0)|² + r for all y, and
             Σ |f(c) − f(0)|² + r = Σ |f(0)|²**
    gap      **if in addition γ N(w) ≤ Σ |f(w) − f(0)|² for all w, then γ N(c) ≤ Σ |f(0)|²: the shift is bounded by the gap**
    ah_*     sums, products with constants, conjugation keep the class
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LeastSq
import ym.PlaqBack

namespace AffSq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap
open SheetSum (qa qg h4_ext)
open GaussSum (sm sm_nn)
open LeastSq (cn cb ip rs)

/-- all coordinates 0 -/
def z0 : Nat → Q := fun _ => ratR.zero
/-- the point y + k d -/
def ln (y : Nat → Q) (k : Q) (d : Nat → Q) : Nat → Q := fun i => ratR.add (y i) (ratR.mul k (d i))

/-! ## one function with values in the numbers -/

section
variable {A : Type} (a : A)

/-- the vectors of the coordinates -/
def vc : (n : Nat) → ((Nat → Q) → A → Q) → List (A → Q)
  | 0, _ => []
  | n + 1, F => (fun a => ratR.add (F (cn ratR.one z0) a) (ratR.neg (F z0 a))) :: vc n (fun y => F (cn ratR.zero y))

/-- **an affine function by its vectors** -/
theorem rep : ∀ (n : Nat) (F : (Nat → Q) → A → Q),
    (∀ y d k, F (ln y k d) a = ratR.add (F y a) (ratR.mul k (ratR.add (F d a) (ratR.neg (F z0 a))))) → (∀ y y', (∀ i, i < n → y i = y' i) → F y a = F y' a) →
    ∀ y, F y a = ratR.add (cb (vc n F) y a) (F z0 a)
  | 0, F, _, hd, y => by
    rw [hd y z0 (fun i h => absurd h (Nat.not_lt_zero i))]
    show F z0 a = ratR.add ratR.zero (F z0 a)
    generalize F z0 a = x
    lib_ring
  | n + 1, F, hf, hd, y => by
    have e0 : F (cn ratR.zero z0) a = F z0 a := hd _ _ (fun i _ => match i with
      | 0 => rfl
      | _ + 1 => rfl)
    have e1 : F y a = F (ln (cn ratR.zero (fun i => y (i + 1))) (y 0) (cn ratR.one z0)) a := hd _ _ (fun i _ => match i with
      | 0 => by
        show y 0 = ratR.add ratR.zero (ratR.mul (y 0) ratR.one)
        generalize y 0 = x
        lib_ring
      | i + 1 => by
        show y (i + 1) = ratR.add (y (i + 1)) (ratR.mul (y 0) ratR.zero)
        generalize y 0 = x
        generalize y (i + 1) = x'
        lib_ring)
    have ih := rep n (fun y => F (cn ratR.zero y))
      (fun y d k => (hd (cn ratR.zero (ln y k d)) (ln (cn ratR.zero y) k (cn ratR.zero d)) (fun i _ => match i with
        | 0 => by
          show ratR.zero = ratR.add ratR.zero (ratR.mul k ratR.zero)
          lib_ring
        | _ + 1 => rfl)).trans ((hf _ _ _).trans (by
          show _ = ratR.add (F (cn ratR.zero y) a) (ratR.mul k (ratR.add (F (cn ratR.zero d) a) (ratR.neg (F (cn ratR.zero z0) a))))
          rw [e0])))
      (fun y y' h => hd _ _ (fun i hi => match i, hi with
        | 0, _ => rfl
        | i + 1, hi => h i (Nat.lt_of_succ_lt_succ hi)))
      (fun i => y (i + 1))
    have ih' : F (cn ratR.zero (fun i => y (i + 1))) a = ratR.add (cb (vc n (fun y => F (cn ratR.zero y))) (fun i => y (i + 1)) a) (F (cn ratR.zero z0) a) := ih
    refine e1.trans ((hf _ _ _).trans ?_)
    rw [ih', e0]
    show _ = ratR.add (ratR.add (ratR.mul (y 0) (ratR.add (F (cn ratR.one z0) a) (ratR.neg (F z0 a)))) (cb (vc n (fun y => F (cn ratR.zero y))) (fun i => y (i + 1)) a)) (F z0 a)
    generalize cb (vc n (fun y => F (cn ratR.zero y))) (fun i => y (i + 1)) a = x
    generalize F z0 a = x'
    generalize F (cn ratR.one z0) a = x''
    lib_ring
end

/-! ## values in the quaternions -/

/-- a multiple -/
def qs (k : Q) (a : H4 Q) : H4 Q := ⟨ratR.mul k a.w, sc ratR k a.v⟩
/-- the point p + k (q − r) -/
def mx (p : H4 Q) (k : Q) (q r : H4 Q) : H4 Q := qa ratR p (qs k (qa ratR q (qg ratR r)))

/-- affine, in the first n coordinates -/
structure Ah (n : Nat) (f : (Nat → Q) → H4 Q) : Prop where
  li : ∀ y d k, f (ln y k d) = mx (f y) k (f d) (f z0)
  dp : ∀ y y', (∀ i, i < n → y i = y' i) → f y = f y'

theorem mx_c (c : H4 Q) (k : Q) : c = mx c k c c := by
  apply h4_ext <;>
  · cases c with | mk c0 v =>
    cases v
    dsimp only [mx, qs, qa, qg, ad, ng, sc]
    lib_ring
theorem mx_ad (p q r p' q' r' : H4 Q) (k : Q) : qa ratR (mx p k q r) (mx p' k q' r') = mx (qa ratR p p') k (qa ratR q q') (qa ratR r r') := by
  apply h4_ext <;>
  · cases p with | mk p0 v1 =>
    cases v1
    cases q with | mk q0 v2 =>
    cases v2
    cases r with | mk r0 v3 =>
    cases v3
    cases p' with | mk s0 v4 =>
    cases v4
    cases q' with | mk t0 v5 =>
    cases v5
    cases r' with | mk u0 v6 =>
    cases v6
    dsimp only [mx, qs, qa, qg, ad, ng, sc]
    lib_ring
theorem mx_ng (p q r : H4 Q) (k : Q) : qg ratR (mx p k q r) = mx (qg ratR p) k (qg ratR q) (qg ratR r) := by
  apply h4_ext <;>
  · cases p with | mk p0 v1 =>
    cases v1
    cases q with | mk q0 v2 =>
    cases v2
    cases r with | mk r0 v3 =>
    cases v3
    dsimp only [mx, qs, qa, qg, ad, ng, sc]
    lib_ring
theorem mx_qc (p q r : H4 Q) (k : Q) : qc ratR (mx p k q r) = mx (qc ratR p) k (qc ratR q) (qc ratR r) := by
  apply h4_ext <;>
  · cases p with | mk p0 v1 =>
    cases v1
    cases q with | mk q0 v2 =>
    cases v2
    cases r with | mk r0 v3 =>
    cases v3
    dsimp only [mx, qs, qa, qg, qc, ad, ng, sc] <;> lib_ring
theorem mx_l (c p q r : H4 Q) (k : Q) : qm ratR c (mx p k q r) = mx (qm ratR c p) k (qm ratR c q) (qm ratR c r) := by
  apply h4_ext <;>
  · cases c with | mk c0 v =>
    cases v
    cases p with | mk p0 v1 =>
    cases v1
    cases q with | mk q0 v2 =>
    cases v2
    cases r with | mk r0 v3 =>
    cases v3
    dsimp only [mx, qs, qa, qg, qm, dot, cr, ad, ng, sc]
    lib_ring
theorem mx_r (c p q r : H4 Q) (k : Q) : qm ratR (mx p k q r) c = mx (qm ratR p c) k (qm ratR q c) (qm ratR r c) := by
  apply h4_ext <;>
  · cases c with | mk c0 v =>
    cases v
    cases p with | mk p0 v1 =>
    cases v1
    cases q with | mk q0 v2 =>
    cases v2
    cases r with | mk r0 v3 =>
    cases v3
    dsimp only [mx, qs, qa, qg, qm, dot, cr, ad, ng, sc]
    lib_ring

section
variable {n : Nat} {f g : (Nat → Q) → H4 Q}

theorem ah_c (c : H4 Q) : Ah n (fun _ => c) := ⟨fun _ _ k => mx_c c k, fun _ _ _ => rfl⟩
theorem ah_ad (hf : Ah n f) (hg : Ah n g) : Ah n (fun y => qa ratR (f y) (g y)) :=
  ⟨fun y d k => by
    show qa ratR (f (ln y k d)) (g (ln y k d)) = _
    rw [hf.li, hg.li]
    exact mx_ad _ _ _ _ _ _ k, fun y y' h => by
    show qa ratR (f y) (g y) = qa ratR (f y') (g y')
    rw [hf.dp y y' h, hg.dp y y' h]⟩
theorem ah_ng (hf : Ah n f) : Ah n (fun y => qg ratR (f y)) := ⟨fun y d k => (congrArg (qg ratR) (hf.li y d k)).trans (mx_ng _ _ _ k), fun y y' h => congrArg (qg ratR) (hf.dp y y' h)⟩
theorem ah_qc (hf : Ah n f) : Ah n (fun y => qc ratR (f y)) := ⟨fun y d k => (congrArg (qc ratR) (hf.li y d k)).trans (mx_qc _ _ _ k), fun y y' h => congrArg (qc ratR) (hf.dp y y' h)⟩
theorem ah_l (c : H4 Q) (hf : Ah n f) : Ah n (fun y => qm ratR c (f y)) := ⟨fun y d k => (congrArg (qm ratR c) (hf.li y d k)).trans (mx_l c _ _ _ k), fun y y' h => congrArg (qm ratR c) (hf.dp y y' h)⟩
theorem ah_r (c : H4 Q) (hf : Ah n f) : Ah n (fun y => qm ratR (f y) c) :=
  ⟨fun y d k => (congrArg (fun z => qm ratR z c) (hf.li y d k)).trans (mx_r c _ _ _ k), fun y y' h => congrArg (fun z => qm ratR z c) (hf.dp y y' h)⟩
end

/-- the components -/
def cp (q : H4 Q) : Nat → Q
  | 0 => q.w
  | 1 => q.v.x
  | 2 => q.v.y
  | _ + 3 => q.v.z

theorem cp_mx (p : H4 Q) (k : Q) (q r : H4 Q) : ∀ j, cp (mx p k q r) j = ratR.add (cp p j) (ratR.mul k (ratR.add (cp q j) (ratR.neg (cp r j))))
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem cp_df (q r : H4 Q) : ∀ j, cp (qa ratR q (qg ratR r)) j = ratR.add (cp q j) (ratR.neg (cp r j))
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- the functions with the four components -/
def J : List ((Nat → Q) → H4 Q) → List (((Nat → Q) → H4 Q) × Nat)
  | [] => []
  | f :: l => (f, 0) :: (f, 1) :: (f, 2) :: (f, 3) :: J l

theorem J_mem (a : ((Nat → Q) → H4 Q) × Nat) : ∀ l, a ∈ J l → a.1 ∈ l
  | [], h => nomatch h
  | f :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ h =>
        cases h with
        | head => exact List.Mem.head _
        | tail _ h =>
          cases h with
          | head => exact List.Mem.head _
          | tail _ h => exact List.Mem.tail _ (J_mem a l h)

theorem sm_J (G : ((Nat → Q) → H4 Q) → H4 Q) : ∀ l, sm ratR (fun a => ratR.mul (cp (G a.1) a.2) (cp (G a.1) a.2)) (J l) = sm ratR (fun f => qn ratR (G f)) l
  | [] => rfl
  | f :: l => by
    show ratR.add (ratR.mul (G f).w (G f).w) (ratR.add (ratR.mul (G f).v.x (G f).v.x) (ratR.add (ratR.mul (G f).v.y (G f).v.y) (ratR.add (ratR.mul (G f).v.z (G f).v.z) (sm ratR _ (J l))))) =
      ratR.add (qn ratR (G f)) (sm ratR (fun f => qn ratR (G f)) l)
    rw [sm_J G l]
    generalize sm ratR (fun f => qn ratR (G f)) l = x
    generalize G f = q
    cases q with | mk q0 v =>
    cases v
    dsimp only [qn, nr, dot]
    lib_ring

/-- the part of second order -/
def Q0 (l : List ((Nat → Q) → H4 Q)) (w : Nat → Q) : Q := sm ratR (fun f => qn ratR (qa ratR (f w) (qg ratR (f z0)))) l

/-- **a sum of squares of affine functions** -/
theorem cen (n : Nat) (l : List ((Nat → Q) → H4 Q)) (h : ∀ f, f ∈ l → Ah n f) : ∃ (c : Nat → Q) (r : Q), ratO.le ratR.zero r ∧
    (∀ y, sm ratR (fun f => qn ratR (f y)) l = ratR.add (Q0 l (ln y ratR.one c)) r) ∧ ratR.add (Q0 l c) r = sm ratR (fun f => qn ratR (f z0)) l := by
  -- the functions of the pairs
  have R : ∀ a, a ∈ J l → ∀ y, cp (a.1 y) a.2 = ratR.add (cb (vc n (fun y (a : ((Nat → Q) → H4 Q) × Nat) => cp (a.1 y) a.2)) y a) (cp (a.1 z0) a.2) := fun a ha =>
    rep a n (fun y (a : ((Nat → Q) → H4 Q) × Nat) => cp (a.1 y) a.2)
      (fun y d k => (congrArg (fun q => cp q a.2) ((h a.1 (J_mem a l ha)).li y d k)).trans (cp_mx _ k _ _ a.2))
      (fun y y' e => congrArg (fun q => cp q a.2) ((h a.1 (J_mem a l ha)).dp y y' e))
  generalize vc n (fun y (a : ((Nat → Q) → H4 Q) × Nat) => cp (a.1 y) a.2) = g at R
  have q0 : ∀ w, ip (J l) (cb g w) (cb g w) = Q0 l w := fun w => by
    refine Eq.trans (GaugeAct.sm_cgm _ _ (J l) (fun a ha => ?_)) (sm_J (fun f => qa ratR (f w) (qg ratR (f z0))) l)
    have e : cb g w a = cp (qa ratR (a.1 w) (qg ratR (a.1 z0))) a.2 := by
      rw [cp_df, R a ha w]
      generalize cb g w a = x
      generalize cp (a.1 z0) a.2 = x'
      lib_ring
    show ratR.mul (cb g w a) (cb g w a) = _
    rw [e]
  obtain ⟨c, h1, h2⟩ := LeastSq.centre (J l) g (fun a => cp (a.1 z0) a.2)
  refine ⟨c, ip (J l) (rs (fun a => cp (a.1 z0) a.2) g c) (rs (fun a => cp (a.1 z0) a.2) g c), sm_nn ratR ratO _ _ (fun a _ => SphPos.sq0 _), fun y => ?_, ?_⟩
  · rw [← q0]
    refine Eq.trans (Eq.trans (sm_J (fun f => f y) l).symm (GaugeAct.sm_cgm _ _ (J l) (fun a ha => ?_))) (h1 y)
    show ratR.mul (cp (a.1 y) a.2) (cp (a.1 y) a.2) = _
    rw [R a ha y]
  · rw [← q0]
    exact h2.trans (sm_J (fun f => f z0) l)

/-- **the shift is bounded by the gap** -/
theorem gap (n : Nat) (l : List ((Nat → Q) → H4 Q)) (h : ∀ f, f ∈ l → Ah n f) (γ : Q) (N : (Nat → Q) → Q) (hg : ∀ w, ratO.le (ratR.mul γ (N w)) (Q0 l w)) :
    ∃ (c : Nat → Q) (r : Q), ratO.le ratR.zero r ∧ ratO.le r (sm ratR (fun f => qn ratR (f z0)) l) ∧ ratO.le (ratR.mul γ (N c)) (sm ratR (fun f => qn ratR (f z0)) l) ∧
    ∀ y, sm ratR (fun f => qn ratR (f y)) l = ratR.add (Q0 l (ln y ratR.one c)) r := by
  obtain ⟨c, r, r0, e, s⟩ := cen n l h
  have q : ratO.le ratR.zero (Q0 l c) := sm_nn ratR ratO _ _ (fun f _ => PlaqQuad.qn0 ratR ratO _)
  refine ⟨c, r, r0, ?_, ?_, e⟩
  · rw [← s]
    exact of_cert ratR ratO _ _ _ q (by
      generalize Q0 l c = x
      lib_ring)
  · rw [← s]
    exact ratO.le_trans _ _ _ (hg c) (of_cert ratR ratO _ _ _ r0 (by
      generalize Q0 l c = x
      lib_ring))

end AffSq
#print axioms AffSq.rep
#print axioms AffSq.mx_c
#print axioms AffSq.mx_ad
#print axioms AffSq.mx_ng
#print axioms AffSq.mx_qc
#print axioms AffSq.mx_l
#print axioms AffSq.mx_r
#print axioms AffSq.ah_c
#print axioms AffSq.ah_ad
#print axioms AffSq.ah_ng
#print axioms AffSq.ah_qc
#print axioms AffSq.ah_l
#print axioms AffSq.ah_r
#print axioms AffSq.cp_mx
#print axioms AffSq.cp_df
#print axioms AffSq.J_mem
#print axioms AffSq.sm_J
#print axioms AffSq.cen
#print axioms AffSq.gap
