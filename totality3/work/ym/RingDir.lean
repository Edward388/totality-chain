/-
  ym/RingDir — T45, CL1-b3 (Band0, region of BandP, step 47m-15af): the modes of a twisted ring with the lower bounds of their masses.
    ring_dir   **for every twist (c, d) of the circle, every j and δ > 0 there is an orthogonal system of the ring of length 2^(j+1), in which its form is diagonal up to
               the error of ym/RingForm, with masses s_k², where s satisfies the condition ym/NearDir.Drn**
    ring_flat  the same for the ring without twist, with s_0 = 0: the constant mode has mass 0 exactly
  Twists in the lower half circle are treated by the complex conjugate points.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PickTw

namespace RingDir

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing RadMom
open UVRec (to_sub of_cert nn_add)
open OrthSys HalfOb RingForm RingMode AddRing PowTree OnePt GoodPt PickTw
open NumSys (nj)

/-- the complex conjugate -/
def cj (z : Q × Q) : Q × Q := (z.1, ratR.neg z.2)

theorem cj_m (z w : Q × Q) : cm (cj z) (cj w) = cj (cm z w) := pe (by
  unfold cm cj
  dsimp only
  lib_ring) (by
  unfold cm cj
  dsimp only
  lib_ring)

theorem cj_1 (z : Q × Q) (h : C1 z) : C1 (cj z) := by
  unfold C1 at h ⊢
  unfold cj
  dsimp only
  exact Eq.trans (by lib_ring) h

theorem cj_d (z : Q × Q) : ∀ i, dq i (cj z) = cj (dq i z)
  | 0 => rfl
  | i + 1 => by
    show sq (dq i (cj z)) = cj (sq (dq i z))
    rw [cj_d z i, sq_cm, sq_cm, cj_m]

theorem cj_p (z : Q × Q) : ∀ n, cp (cj z) n = cj (cp z n)
  | 0 => pe rfl (by
    show ratR.zero = ratR.neg ratR.zero
    lib_ring)
  | n + 1 => by
    show cm (cj z) (cp (cj z) n) = cj (cm z (cp z n))
    rw [cj_p z n, cj_m]

theorem cj_s (a b : Q × Q) (k : Nat) : sk (cj a) (cj b) k = ratR.neg (sk a b k) := by
  unfold sk
  rw [cj_p, cj_m]
  unfold cj
  dsimp only
  lib_ring

/-- twists near under conjugation -/
theorem cj_n (δ c s : Q) (z : Q × Q) (h : Nr δ c (ratR.neg s) z.1 z.2) : Nr δ c s (cj z).1 (cj z).2 := by
  obtain ⟨a, b⟩ := ab_nr _ _ _ _ _ h
  refine TreeFit.nr_ab _ _ _ _ _ a ?_
  have t := TreeFit.ng _ _ b
  rw [show ratR.neg (ratR.add z.2 (ratR.neg (ratR.neg s))) = ratR.add (cj z).2 (ratR.neg s) from by
    unfold cj
    dsimp only
    lib_ring] at t
  exact t

/-- a system with other names of the masses -/
theorem cs_m {Y : Type} {s : (Y → Q) → Q} {F : (Sum Y Y → Q) → Q} {T R : (Sum Y Y → Q) → Sum Y Y → Q} {lam ε : Q} {μ μ' : Y → Q} (h : ∀ x, μ x = μ' x) (r : Cs s F T R lam ε μ) : Cs s F T R lam ε μ' := by
  have di : ∀ g : Sum Y Y → Q, Di s μ' g = Di s μ g := fun g =>
    (sm_d r.sm r.sm).ex _ _ (fun k => congrArg (fun z => ratR.mul z (ratR.mul (g k) (g k))) (h (pl k)).symm)
  exact ⟨r.sm, r.mn, r.ob, r.ji, r.fx, r.l0, fun f => by
    rw [di]
    exact r.up f, fun f => by
    rw [di]
    exact r.dn f⟩

theorem nr_w (δ δ' c s c' s' : Q) (h : ratO.le δ δ') (n : Nr δ c s c' s') : Nr δ' c s c' s' := by
  obtain ⟨a, b⟩ := ab_nr _ _ _ _ _ n
  exact TreeFit.nr_ab _ _ _ _ _ (ab_le ratR ratO _ _ _ a h) (ab_le ratR ratO _ _ _ b h)

/-- the point b = g^(2^(e+1)) -/
theorem b_n (j e : Nat) (g : Q × Q) : dq (j + 1) (cp g (nj (e + 1) 1)) = dq (j + (e + 1) + 1) g := by
  have eL : j + (e + 1) + 1 = j + 1 + (e + 1) := by lib_nat
  rw [eL, dq_cp, cp_mul, dq_cp g (j + 1 + (e + 1)), ← nj_nj (j + 1) (e + 1), nj_mul (j + 1) (nj (e + 1) 1)]

/-- the masses from the numbers s -/
def qm (j : Nat) (s : Nat → Q) (x : Pt (j + 1)) : Q := ratR.mul (s (ex (j + 1) x)) (s (ex (j + 1) x))

/-- the numbers s satisfy the conditions of ym/NearDir -/
def Dn (j : Nat) (s : Nat → Q) : Prop := NearDir.Drn ratR ratO (nj j 1) s

/-- **the modes of a ring with any twist, with bounds of the masses** -/
theorem ring_dir (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le (ratR.add δ δ) ratR.one) (j : Nat) (c d : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one) :
    ∃ s, Dn j s ∧ ∃ T R, Cs (ps (j + 1)) (En (j + 1) c d) T R (l2 (j + 1)) (er (ratR.add δ δ) (j + 2)) (qm j s) := by
  obtain ⟨η, pη, h1, e, P⟩ := pick δ hδ
  obtain ⟨g, hg, hn⟩ := good (j + (e + 1)) η pη
  have hb : Nr δ (ratR.neg ratR.one) ratR.zero (dq (j + 1) (cp g (nj (e + 1) 1))).1 (dq (j + 1) (cp g (nj (e + 1) 1))).2 := by
    rw [b_n]
    exact nr_w _ _ _ _ _ _ h1 hn
  have dd : ratO.le δ (ratR.add δ δ) := of_cert ratR ratO _ _ _ hδ.1 (by lib_ring)
  have cb := c1_p g hg.1 (nj (e + 1) 1)
  cases ratO.le_total ratR.zero d with
  | inl d0 =>
    obtain ⟨m, hm, n⟩ := P j g hg hn (c, d) h d0
    exact ⟨_, drn j e m g hg hm, _, _, pow_cs δ hδ.1 δ1 j (cp g m) _ (c1_p g hg.1 m) cb c d h hb (nr_w _ _ _ _ _ _ dd n)⟩
  | inr d0 =>
    have h' : C1 (c, ratR.neg d) := cj_1 (c, d) h
    have d0' : ratO.le ratR.zero (ratR.neg d) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ d0) (by lib_ring)
    obtain ⟨m, hm, n⟩ := P j g hg hn (c, ratR.neg d) h' d0'
    have hb' : Nr δ (ratR.neg ratR.one) ratR.zero (dq (j + 1) (cj (cp g (nj (e + 1) 1)))).1 (dq (j + 1) (cj (cp g (nj (e + 1) 1)))).2 := by
      rw [cj_d]
      refine cj_n _ _ _ _ ?_
      rw [show ratR.neg ratR.zero = ratR.zero from by lib_ring]
      exact hb
    have n' : Nr (ratR.add δ δ) c d (dq (j + 2) (cj (cp g m))).1 (dq (j + 2) (cj (cp g m))).2 := by
      rw [cj_d]
      exact cj_n _ _ _ _ (nr_w _ _ _ _ _ _ dd n)
    refine ⟨_, drn j e m g hg hm, _, _, cs_m (fun x => ?_) (pow_cs δ hδ.1 δ1 j (cj (cp g m)) _ (cj_1 _ (c1_p g hg.1 m)) (cj_1 _ cb) c d h hb' n')⟩
    unfold qm
    rw [cj_s]
    lib_ring

/-- **the ring without twist** -/
theorem ring_flat (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le (ratR.add δ δ) ratR.one) (j : Nat) :
    ∃ s, Dn j s ∧ s 0 = ratR.zero ∧ ∃ T R, Cs (ps (j + 1)) (En (j + 1) ratR.one ratR.zero) T R (l2 (j + 1)) (er (ratR.add δ δ) (j + 2)) (qm j s) := by
  obtain ⟨g, hg, hn⟩ := good (j + (0 + 1)) δ hδ
  have hb : Nr δ (ratR.neg ratR.one) ratR.zero (dq (j + 1) (cp g (nj (0 + 1) 1))).1 (dq (j + 1) (cp g (nj (0 + 1) 1))).2 := by
    rw [b_n]
    exact hn
  have d2 := nn_add ratR ratO _ _ hδ.1 hδ.1
  have o : ∀ i, dq i (ratR.one, ratR.zero) = (ratR.one, ratR.zero) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      show sq (dq i (ratR.one, ratR.zero)) = _
      rw [ih, sq_cm, cm_1]
  have n : Nr (ratR.add δ δ) ratR.one ratR.zero (dq (j + 2) (cp g 0)).1 (dq (j + 2) (cp g 0)).2 := by
    show Nr (ratR.add δ δ) ratR.one ratR.zero (dq (j + 2) (ratR.one, ratR.zero)).1 (dq (j + 2) (ratR.one, ratR.zero)).2
    rw [o]
    exact nr_0 _ d2 _ _
  refine ⟨_, drn j 0 0 g hg (Nat.zero_le _), ?_, _, _, pow_cs δ hδ.1 δ1 j (cp g 0) _ (c1_p g hg.1 0) (c1_p g hg.1 (nj (0 + 1) 1)) ratR.one ratR.zero (by lib_ring) hb n⟩
  show ratR.mul (ratR.add ratR.one ratR.one) (cm (ratR.one, ratR.zero) (ratR.one, ratR.zero)).2 = ratR.zero
  rw [cm_1]
  show ratR.mul (ratR.add ratR.one ratR.one) ratR.zero = ratR.zero
  lib_ring

/-- the error of a slice -/
def e3 (δ : Q) (j : Nat) : Q := ratR.add (ratR.add (er (ratR.add δ δ) (j + 2)) (er (ratR.add δ δ) (j + 2))) (er (ratR.add δ δ) (j + 2))

/-- three rings make a slice -/
theorem three (δ : Q) (j : Nat) (w1 w2 w3 : Q × Q) (s1 s2 s3 : Nat → Q)
    (a : ∃ T R, Cs (ps (j + 1)) (En (j + 1) w1.1 w1.2) T R (l2 (j + 1)) (er (ratR.add δ δ) (j + 2)) (qm j s1))
    (b : ∃ T R, Cs (ps (j + 1)) (En (j + 1) w2.1 w2.2) T R (l2 (j + 1)) (er (ratR.add δ δ) (j + 2)) (qm j s2))
    (c : ∃ T R, Cs (ps (j + 1)) (En (j + 1) w3.1 w3.2) T R (l2 (j + 1)) (er (ratR.add δ δ) (j + 2)) (qm j s3)) :
    ∃ T R, Cs (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (Sl (j + 1) w1 w2 w3) T R (ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1)))) (e3 δ j)
      (mm (qm j s1) (mm (qm j s2) (qm j s3))) := by
  obtain ⟨_, _, a⟩ := a
  obtain ⟨_, _, b⟩ := b
  obtain ⟨_, _, c⟩ := c
  have p := prod b (ring_tn (j + 1) _ _) c (sw_ps (j + 1) (ps_sm (j + 1)))
  exact ⟨_, _, prod a (ring_tn (j + 1) _ _) p (sw_ps (j + 1) (sm_p (ps_sm (j + 1)) (ps_sm (j + 1))))⟩

/-- **the modes of a slice with any twists, with bounds of the masses** -/
theorem slice_dir (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le (ratR.add δ δ) ratR.one) (j : Nat) (w1 w2 w3 : Q × Q) (h1 : C1 w1) (h2 : C1 w2) (h3 : C1 w3) :
    ∃ s1 s2 s3, Dn j s1 ∧ Dn j s2 ∧ Dn j s3 ∧ ∃ T R, Cs (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (Sl (j + 1) w1 w2 w3) T R
      (ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1)))) (e3 δ j) (mm (qm j s1) (mm (qm j s2) (qm j s3))) := by
  obtain ⟨s1, a, a'⟩ := ring_dir δ hδ δ1 j w1.1 w1.2 h1
  obtain ⟨s2, b, b'⟩ := ring_dir δ hδ δ1 j w2.1 w2.2 h2
  obtain ⟨s3, c, c'⟩ := ring_dir δ hδ δ1 j w3.1 w3.2 h3
  exact ⟨s1, s2, s3, a, b, c, three δ j w1 w2 w3 s1 s2 s3 a' b' c'⟩

/-- **the slice without twist; the mode (0, 0, 0) has mass 0** -/
theorem slice_flat (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le (ratR.add δ δ) ratR.one) (j : Nat) :
    ∃ s, Dn j s ∧ s 0 = ratR.zero ∧ ∃ T R, Cs (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (Sl (j + 1) (ratR.one, ratR.zero) (ratR.one, ratR.zero) (ratR.one, ratR.zero)) T R
      (ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1)))) (e3 δ j) (mm (qm j s) (mm (qm j s) (qm j s))) := by
  obtain ⟨s, a, z, a'⟩ := ring_flat δ hδ δ1 j
  exact ⟨s, a, z, three δ j _ _ _ s s s a' a' a'⟩

end RingDir
#print axioms RingDir.cj_m
#print axioms RingDir.cj_1
#print axioms RingDir.cj_d
#print axioms RingDir.cj_p
#print axioms RingDir.cj_s
#print axioms RingDir.cj_n
#print axioms RingDir.cs_m
#print axioms RingDir.nr_w
#print axioms RingDir.b_n
#print axioms RingDir.ring_dir
#print axioms RingDir.ring_flat
#print axioms RingDir.three
#print axioms RingDir.slice_dir
#print axioms RingDir.slice_flat
