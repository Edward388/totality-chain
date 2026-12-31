/-
  ym/FormBase — T45, CL1-b3 (Band0, region of BandP, step 47m-11j): the form of ym/FixBase is a symmetric biadditive form plus a linear part, and the linear part
  does not enter the exchange.
  The coordinates ℓ are functions from the links to the quaternions, L the covariant curl at the base x, c_q = P₀ − 1 the defects of the base.
    lq_ad …   L is linear
    lb        **B(ℓ, ℓ') = Σ_q <L_q ℓ, L_q ℓ'> is a symmetric form in the sense of ym/ClassPath**, nn: B(ℓ, ℓ) ≥ 0
    split     **Σ_q |L_q ℓ + c_q|² = B(ℓ, ℓ) + 2 λ(ℓ) + C, where λ(ℓ) = Σ_q <L_q ℓ, c_q> is linear**
    ex_aff    **if q has the exact exchange of ym/FormSwap, so has q + λ(φ x) + λ(φ y) + C for every additive λ**: the two paths move by h and by −h
  So the holonomies of the base, whose plaquettes are not trivial, cost nothing in the exchange.
  Lean 4 core only, no axioms.
-/
import ym.FixBase
import ym.PathDecay

namespace FormBase

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open GaussSum (sm)
open CellLoss (sm_ad sm_sc sm_cg)
open FixBase (lq fq z0 cj_ad cj_ng ip_ng)
open ClassPath (Lb)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type}

def la (x y : A → H4 R) (i : A) : H4 R := qa K (x i) (y i)
def ln (x : A → H4 R) (i : A) : H4 R := qg K (x i)
/-- a multiple -/
def qs (c : R) (q : H4 R) : H4 R := ⟨K.mul c q.w, ⟨K.mul c q.v.x, K.mul c q.v.y, K.mul c q.v.z⟩⟩
def ls (c : R) (x : A → H4 R) (i : A) : H4 R := qs K c (x i)
def lz (_ : A) : H4 R := z0 K

theorem cj_qs (g a : H4 R) (c : R) : cj K g (qs K c a) = qs K c (cj K g a) := by
  have e1 : ∀ g a : H4 R, qm K g (qs K c a) = qs K c (qm K g a) := fun g a => by
    cases g with | mk a0 v =>
    cases v
    cases a with | mk c0 t =>
    cases t
    apply h4_ext <;> (dsimp only [qs, qm, dot, cr, sc, ad]; lib_ring)
  have e2 : ∀ g a : H4 R, qm K (qs K c a) g = qs K c (qm K a g) := fun g a => by
    cases g with | mk a0 v =>
    cases v
    cases a with | mk c0 t =>
    cases t
    apply h4_ext <;> (dsimp only [qs, qm, dot, cr, sc, ad]; lib_ring)
  unfold cj
  rw [e1, e2]

theorem qc_ad (a b : H4 R) : qc K (qa K a b) = qa K (qc K a) (qc K b) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [qa, qc, ad, ng]; try lib_ring)
theorem qc_ng (a : H4 R) : qc K (qg K a) = qg K (qc K a) := by
  cases a with | mk a0 v =>
  cases v
  apply h4_ext <;> (dsimp only [qg, qc, ng]; try lib_ring)
theorem qc_qs (c : R) (a : H4 R) : qc K (qs K c a) = qs K c (qc K a) := by
  cases a with | mk a0 v =>
  cases v
  apply h4_ext <;> (dsimp only [qs, qc, ng]; try lib_ring)

theorem lq_ad (x l l' : A → H4 R) (p : A × A × A × A) : lq K x (la K l l') p = qa K (lq K x l p) (lq K x l' p) := by
  unfold lq la
  rw [qc_ad, qc_ad, cj_ad, cj_ad, cj_ad, cj_ad]
  generalize cj K (x p.1) (l p.1) = a
  generalize cj K (x p.1) (l' p.1) = a'
  generalize cj K (qm K (x p.1) (x p.2.1)) (l p.2.1) = b
  generalize cj K (qm K (x p.1) (x p.2.1)) (l' p.2.1) = b'
  generalize cj K (qm K (x p.1) (x p.2.1)) (qc K (l p.2.2.1)) = c
  generalize cj K (qm K (x p.1) (x p.2.1)) (qc K (l' p.2.2.1)) = c'
  generalize cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (l p.2.2.2)) = d
  generalize cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (l' p.2.2.2)) = d'
  apply h4_ext <;> (dsimp only [z0, qa, ad]; lib_ring)

theorem lq_ng (x l : A → H4 R) (p : A × A × A × A) : lq K x (ln K l) p = qg K (lq K x l p) := by
  unfold lq ln
  rw [qc_ng, qc_ng, cj_ng, cj_ng, cj_ng, cj_ng]
  generalize cj K (x p.1) (l p.1) = a
  generalize cj K (qm K (x p.1) (x p.2.1)) (l p.2.1) = b
  generalize cj K (qm K (x p.1) (x p.2.1)) (qc K (l p.2.2.1)) = c
  generalize cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (l p.2.2.2)) = d
  apply h4_ext <;> (dsimp only [z0, qa, qg, ad, ng]; lib_ring)

theorem lq_sc (x l : A → H4 R) (c : R) (p : A × A × A × A) : lq K x (ls K c l) p = qs K c (lq K x l p) := by
  unfold lq ls
  rw [qc_qs, qc_qs, cj_qs, cj_qs, cj_qs, cj_qs]
  generalize cj K (x p.1) (l p.1) = a
  generalize cj K (qm K (x p.1) (x p.2.1)) (l p.2.1) = b
  generalize cj K (qm K (x p.1) (x p.2.1)) (qc K (l p.2.2.1)) = c
  generalize cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (l p.2.2.2)) = d
  apply h4_ext <;> (dsimp only [z0, qa, qs, ad]; lib_ring)

theorem ip_sy (a b : H4 R) : ip K a b = ip K b a := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk c0 t =>
  cases t
  dsimp only [ip, qm, qc, dot, ng]
  lib_ring
theorem ip_ad (a b c : H4 R) : ip K a (qa K b c) = K.add (ip K a b) (ip K a c) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk c0 t =>
  cases t
  cases c with | mk d0 r =>
  cases r
  dsimp only [ip, qm, qc, qa, dot, ad, ng]
  lib_ring
theorem ip_sc (a b : H4 R) (c : R) : ip K a (qs K c b) = K.mul c (ip K a b) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk c0 t =>
  cases t
  dsimp only [ip, qm, qc, qs, dot, ng]
  lib_ring
theorem ip_qn (a : H4 R) : ip K a a = qn K a := by
  cases a with | mk a0 v =>
  cases v
  dsimp only [ip, qn, nr, qm, qc, dot, ng]
  lib_ring

theorem sm_ng {B : Type} (f : B → R) : ∀ P : List B, sm K (fun a => K.neg (f a)) P = K.neg (sm K f P)
  | [] => by
    show K.zero = K.neg K.zero
    lib_ring
  | a :: P => by
    show K.add (K.neg (f a)) (sm K (fun a => K.neg (f a)) P) = K.neg (K.add (f a) (sm K f P))
    rw [sm_ng f P]
    lib_ring

variable (x : A → H4 R) (P : List (A × A × A × A))

/-- the form -/
def B (l l' : A → H4 R) : R := sm K (fun q => ip K (lq K x l q) (lq K x l' q)) P

theorem b_sc (c : R) (l l' : A → H4 R) : B K x P l (ls K c l') = K.mul c (B K x P l l') := by
  unfold B
  rw [← sm_sc]
  refine sm_cg K _ _ (fun q => ?_) P
  rw [lq_sc, ip_sc]

/-- **a symmetric form** -/
theorem lb : Lb K (la K) (ln K) (ls K) (lz K) (B K x P) where
  bi := {
    sy := fun l l' => sm_cg K _ _ (fun q => ip_sy K _ _) P
    ar := fun l l' l'' => by
      unfold B
      rw [← sm_ad]
      refine sm_cg K _ _ (fun q => ?_) P
      rw [lq_ad, ip_ad]
    nr := fun l l' => by
      unfold B
      rw [← sm_ng]
      refine sm_cg K _ _ (fun q => ?_) P
      rw [lq_ng, ip_ng] }
  sr := fun c l l' => b_sc K x P c l l'
  zr := fun l => by
    have e : (lz K : A → H4 R) = ls K K.zero (lz K) := by
      show (fun _ => z0 K) = (fun _ => qs K K.zero (z0 K))
      rw [show qs K K.zero (z0 K) = z0 K from by
        apply h4_ext <;> (dsimp only [qs, z0]; lib_ring)]
    rw [e, b_sc]
    generalize B K x P l (lz K) = y
    lib_ring

theorem nn (l : A → H4 R) : O.le K.zero (B K x P l l) := by
  unfold B
  induction P with
  | nil => exact O.le_refl _
  | cons q P ih =>
    refine nn_add K O _ _ ?_ ih
    show O.le K.zero (ip K (lq K x l q) (lq K x l q))
    rw [ip_qn]
    exact qn0 K O _

/-- the linear part -/
def lam (l : A → H4 R) : R := sm K (fun q => ip K (lq K x l q) (m1 K (plq K x q))) P

theorem lam_ad (l l' : A → H4 R) : lam K x P (la K l l') = K.add (lam K x P l) (lam K x P l') := by
  unfold lam
  rw [← sm_ad]
  refine sm_cg K _ _ (fun q => ?_) P
  rw [lq_ad, ip_sy, ip_ad, ip_sy, ip_sy K _ (lq K x l' q)]
theorem lam_ng (l : A → H4 R) : lam K x P (ln K l) = K.neg (lam K x P l) := by
  unfold lam
  rw [← sm_ng]
  refine sm_cg K _ _ (fun q => ?_) P
  rw [lq_ng, ip_sy, ip_ng, ip_sy]

/-- **the form and its linear part** -/
theorem split (l : A → H4 R) : sm K (fq K x l) P = K.add (K.add (B K x P l l) (K.add (lam K x P l) (lam K x P l))) (sm K (fun q => qn K (m1 K (plq K x q))) P) := by
  unfold B lam
  rw [← sm_ad, ← sm_ad, ← sm_ad]
  refine sm_cg K _ _ (fun q => ?_) P
  unfold fq
  rw [qn_add, ip_qn]
  lib_ring

end FormBase

namespace FormBase

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open FormSwap (Ex)

/-- **a linear part does not enter the exchange** -/
theorem ex_aff {S X : Type} (ad : X → X → X) (ng : X → X) (α β : Nat → S → S) (q : S → S → Q) (f : Nat → S → S → Q) (hq : Ex q f α β) (φ : S → X) (h : Nat → X)
    (ha : ∀ t x, φ (α t x) = ad (φ x) (h t)) (hb : ∀ t x, φ (β t x) = ad (φ x) (ng (h t))) (μ : X → Q) (ma : ∀ u v, μ (ad u v) = ratR.add (μ u) (μ v)) (mn : ∀ u, μ (ng u) = ratR.neg (μ u)) (C : Q) :
    Ex (fun x y => ratR.add (ratR.add (q x y) (ratR.add (μ (φ x)) (μ (φ y)))) C) f α β := fun t x x' y y' => by
  have e := hq t x x' y y'
  show ratR.add (ratR.add (ratR.add (ratR.add (q (α t x) (α (t + 1) y)) (ratR.add (μ (φ (α t x))) (μ (φ (α (t + 1) y))))) C)
      (ratR.add (ratR.add (q (β t x') (β (t + 1) y')) (ratR.add (μ (φ (β t x'))) (μ (φ (β (t + 1) y'))))) C)) (f (t + 1) y y') =
    ratR.add (ratR.add (ratR.add (ratR.add (q x y) (ratR.add (μ (φ x)) (μ (φ y)))) C) (ratR.add (ratR.add (q x' y') (ratR.add (μ (φ x')) (μ (φ y')))) C)) (f t x x')
  rw [ha, ha, hb, hb, ma, ma, ma, ma, mn, mn]
  generalize q (α t x) (α (t + 1) y) = x1 at e ⊢
  generalize q (β t x') (β (t + 1) y') = x2 at e ⊢
  generalize f (t + 1) y y' = x3 at e ⊢
  generalize q x y = x4 at e ⊢
  generalize q x' y' = x5 at e ⊢
  generalize f t x x' = x6 at e ⊢
  have e' : x3 = ratR.add (ratR.add (ratR.add x4 x5) x6) (ratR.neg (ratR.add x1 x2)) := by
    rw [← e]
    lib_ring
  rw [e']
  lib_ring

end FormBase
#print axioms FormBase.cj_qs
#print axioms FormBase.qc_ad
#print axioms FormBase.qc_ng
#print axioms FormBase.qc_qs
#print axioms FormBase.lq_ad
#print axioms FormBase.lq_ng
#print axioms FormBase.lq_sc
#print axioms FormBase.ip_sy
#print axioms FormBase.ip_ad
#print axioms FormBase.ip_sc
#print axioms FormBase.ip_qn
#print axioms FormBase.sm_ng
#print axioms FormBase.b_sc
#print axioms FormBase.lb
#print axioms FormBase.nn
#print axioms FormBase.lam_ad
#print axioms FormBase.lam_ng
#print axioms FormBase.split
#print axioms FormBase.ex_aff
