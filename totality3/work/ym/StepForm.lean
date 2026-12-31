/-
  ym/StepForm — T45, CL1-b3 (Band0, region of BandP, step 47m-11n): one time step of the lattice, with its time links, is a sum over plaquettes of one configuration,
  and so it is near a quadratic form.
  Ix is the set of the vertices (for the time links h), of the links of the first slice (x) and of the links of the second slice (y).
    pl_t     re(x_l (h_s y_l h_t⁻¹)⁻¹) is the plaquette (x_l, h_t, y_l, h_s) of the configuration on Ix
    act      **the action a Σ_l re(x_l (h y)_l⁻¹) + b (Σ_p re x_p + Σ_p re y_p) is a sum over the plaquettes on Ix**
    near     **|2 (Max − action) − Q| ≤ (a |L| + 2 b |P|) e, where Q is the sum of the forms of ym/FixBase at one base configuration for h, x and y, and e the error of
             one plaquette**
  The spatial action of the second slice does not change under h, this is not used here: it is written with y.
  The number of links and plaquettes stands in the error.  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.FormBase

namespace StepForm

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open GaussSum (sm)
open PlaqQuad (dfp)
open FixBase (fq er)
open RadMom (ab ab_add)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- vertices, links, links -/
def Ix : Type := Sum Nat (Sum Nat Nat)

/-- the configuration of one step -/
def cfg (h x y : Nat → H4 R) : Ix → H4 R
  | Sum.inl v => h v
  | Sum.inr (Sum.inl l) => x l
  | Sum.inr (Sum.inr l) => y l

/-- the time plaquette over a link from s l to t l -/
def tq (s t : Nat → Nat) (l : Nat) : Ix × Ix × Ix × Ix := (Sum.inr (Sum.inl l), Sum.inl (t l), Sum.inr (Sum.inr l), Sum.inl (s l))
def px (p : Nat × Nat × Nat × Nat) : Ix × Ix × Ix × Ix := (Sum.inr (Sum.inl p.1), Sum.inr (Sum.inl p.2.1), Sum.inr (Sum.inl p.2.2.1), Sum.inr (Sum.inl p.2.2.2))
def py (p : Nat × Nat × Nat × Nat) : Ix × Ix × Ix × Ix := (Sum.inr (Sum.inr p.1), Sum.inr (Sum.inr p.2.1), Sum.inr (Sum.inr p.2.2.1), Sum.inr (Sum.inr p.2.2.2))

/-- the second slice moved by the time links -/
def gy (s t : Nat → Nat) (h y : Nat → H4 R) (l : Nat) : H4 R := qm K (qm K (h (s l)) (y l)) (qc K (h (t l)))

/-- **the time plaquette** -/
theorem pl_t (s t : Nat → Nat) (h x y : Nat → H4 R) (l : Nat) : pl K (cfg h x y) (tq s t l) = StepCost.S K (x l) (gy K s t h y l) := by
  show (qm K (qm K (qm K (x l) (h (t l))) (qc K (y l))) (qc K (h (s l)))).w = (qm K (x l) (qc K (qm K (qm K (h (s l)) (y l)) (qc K (h (t l)))))).w
  rw [qc_qm, qc_qm, TorusComb.qcc]
  repeat rw [qm_assoc]

theorem sm_map {A B : Type} (f : B → R) (g : A → B) : ∀ L : List A, sm K f (L.map g) = sm K (fun a => f (g a)) L
  | [] => rfl
  | a :: L => congrArg (K.add (f (g a))) (sm_map f g L)

theorem sm_mem {A : Type} (f g : A → R) : ∀ L : List A, (∀ a, a ∈ L → f a = g a) → sm K f L = sm K g L
  | [], _ => rfl
  | a :: L, h => by
    show K.add (f a) (sm K f L) = K.add (g a) (sm K g L)
    rw [h a (List.Mem.head _), sm_mem f g L (fun b hb => h b (List.Mem.tail _ hb))]

/-- the greatest value -/
def Mc (a b : R) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) : R := K.add (K.mul a (cN K L.length)) (K.mul b (K.add (cN K P.length) (cN K P.length)))

/-- a sum over the plaquettes on Ix -/
def Ts (a b : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (f : Ix × Ix × Ix × Ix → R) : R :=
  K.add (K.mul a (sm K f (L.map (tq s t)))) (K.mul b (K.add (sm K f (P.map px)) (sm K f (P.map py))))

/-- **the action** -/
theorem act (a b : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (h x y : Nat → H4 R) (y' : Nat → H4 R) (hu : up K P y' = up K P y) (hy : ∀ l, l ∈ L → y' l = gy K s t h y l) :
    ac K a b L P x y' = Ts K a b s t L P (pl K (cfg h x y)) := by
  unfold ac Ts
  rw [hu, sm_map, sm_map, sm_map]
  have e : tp K L x y' = sm K (fun l => pl K (cfg h x y) (tq s t l)) L := sm_mem K _ _ L (fun l hl => by
    rw [pl_t, hy l hl])
  rw [e]
  rfl

/-- twice the defects -/
theorem two {A : Type} (f : A → R) : ∀ P : List A, sm K (fun p => K.add (K.add K.one (K.neg (f p))) (K.add K.one (K.neg (f p)))) P =
    K.add (K.add (cN K P.length) (K.neg (sm K f P))) (K.add (cN K P.length) (K.neg (sm K f P)))
  | [] => by
    show K.zero = K.add (K.add K.zero (K.neg K.zero)) (K.add K.zero (K.neg K.zero))
    lib_ring
  | p :: P => by
    show K.add (K.add (K.add K.one (K.neg (f p))) (K.add K.one (K.neg (f p)))) (sm K _ P) =
      K.add (K.add (K.add K.one (cN K P.length)) (K.neg (K.add (f p) (sm K f P)))) (K.add (K.add K.one (cN K P.length)) (K.neg (K.add (f p) (sm K f P))))
    rw [two f P]
    generalize sm K f P = g
    generalize cN K P.length = n
    lib_ring

theorem len_map {A B : Type} (g : A → B) : ∀ L : List A, (L.map g).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_map g L)

theorem mem_map {A B : Type} (g : A → B) (C : B → Prop) : ∀ L : List A, (∀ a, a ∈ L → C (g a)) → ∀ b, b ∈ L.map g → C b
  | [], _, _, h => nomatch h
  | a :: L, H, b, h => by
    cases h with
    | head => exact H a (List.Mem.head _)
    | tail _ h => exact mem_map g C L (fun a' h' => H a' (List.Mem.tail _ h')) b h

theorem ab_mu (a x c : R) (a0 : O.le K.zero a) (h : ab K O x c) : ab K O (K.mul a x) (K.mul a c) := by
  constructor
  · exact of_cert K O _ _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ h.1)) (by lib_ring)
  · exact of_cert K O _ _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ h.2)) (by lib_ring)

section
variable (rt : Rt K O) (h1 : O.le K.zero K.one) (b0 c d p : R) (b0n : O.le K.zero b0) (B g l : Ix → H4 R) (uB : ∀ i, qn K (B i) = K.one) (hg : ∀ i, Sm K O b0 (g i))
  (hl : ∀ i, Nb K O (qa K (m1 K (g i)) (qg K (l i))) c) (hd : ∀ i, Nb K O (l i) d)
  (a b : R) (an : O.le K.zero a) (bn : O.le K.zero b) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))
  (fT : ∀ i, i ∈ L → Nb K O (m1 K (plq K B (tq s t i))) p) (fX : ∀ q, q ∈ P → Nb K O (m1 K (plq K B (px q))) p) (fY : ∀ q, q ∈ P → Nb K O (m1 K (plq K B (py q))) p)
  (z : Ix → H4 R) (hz : ∀ i, mv K B g i = z i)

include hz in
/-- twice the energy -/
theorem en : K.add (K.add (Mc K a b L P) (K.neg (Ts K a b s t L P (pl K z)))) (K.add (Mc K a b L P) (K.neg (Ts K a b s t L P (pl K z)))) = Ts K a b s t L P (dfp K B g) := by
  have e : ∀ Q : List (Ix × Ix × Ix × Ix), sm K (dfp K B g) Q = K.add (K.add (cN K Q.length) (K.neg (sm K (pl K z) Q))) (K.add (cN K Q.length) (K.neg (sm K (pl K z) Q))) := fun Q => by
    rw [← two K (pl K z) Q]
    refine CellLoss.sm_cg K _ _ (fun q => ?_) Q
    unfold PlaqQuad.dfp FlatStep.pl
    rw [hz, hz, hz, hz]
  unfold Ts Mc
  rw [e, e, e, len_map, len_map, len_map]
  generalize sm K (pl K z) (L.map (tq s t)) = x1
  generalize sm K (pl K z) (P.map px) = x2
  generalize sm K (pl K z) (P.map py) = x3
  generalize cN K L.length = x4
  generalize cN K P.length = x5
  lib_ring

include rt h1 b0n uB hg hl hd an bn fT fX fY hz in
/-- **one step is near a quadratic form** -/
theorem near : ab K O (K.add (K.add (K.add (Mc K a b L P) (K.neg (Ts K a b s t L P (pl K z)))) (K.add (Mc K a b L P) (K.neg (Ts K a b s t L P (pl K z))))) (K.neg (Ts K a b s t L P (fq K B l))))
    (K.mul (Mc K a b L P) (er K b0 c d p)) := by
  rw [en K B g a b s t L P z hz]
  have x1 := FixBase.sum K O rt h1 b0 c d p b0n B g l uB hg hl hd (L.map (tq s t)) (mem_map _ _ L fT)
  have x2 := FixBase.sum K O rt h1 b0 c d p b0n B g l uB hg hl hd (P.map px) (mem_map _ _ P fX)
  have x3 := FixBase.sum K O rt h1 b0 c d p b0n B g l uB hg hl hd (P.map py) (mem_map _ _ P fY)
  rw [len_map] at x1 x2 x3
  have t1 := ab_add K O _ _ _ _ (ab_mu K O a _ _ an x1) (ab_mu K O b _ _ bn (ab_add K O _ _ _ _ x2 x3))
  have e1 : K.add (K.mul a (K.mul (cN K L.length) (er K b0 c d p))) (K.mul b (K.add (K.mul (cN K P.length) (er K b0 c d p)) (K.mul (cN K P.length) (er K b0 c d p)))) =
      K.mul (Mc K a b L P) (er K b0 c d p) := by
    unfold Mc
    generalize er K b0 c d p = y1
    lib_ring
  have e2 : K.add (K.mul a (K.add (sm K (dfp K B g) (L.map (tq s t))) (K.neg (sm K (fq K B l) (L.map (tq s t))))))
      (K.mul b (K.add (K.add (sm K (dfp K B g) (P.map px)) (K.neg (sm K (fq K B l) (P.map px)))) (K.add (sm K (dfp K B g) (P.map py)) (K.neg (sm K (fq K B l) (P.map py)))))) =
      K.add (Ts K a b s t L P (dfp K B g)) (K.neg (Ts K a b s t L P (fq K B l))) := by
    unfold Ts
    lib_ring
  rw [e1, e2] at t1
  exact t1
end

end StepForm
#print axioms StepForm.pl_t
#print axioms StepForm.sm_map
#print axioms StepForm.act
#print axioms StepForm.two
#print axioms StepForm.len_map
#print axioms StepForm.mem_map
#print axioms StepForm.ab_mu
#print axioms StepForm.en
#print axioms StepForm.near
#print axioms StepForm.sm_mem
