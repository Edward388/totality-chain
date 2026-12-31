/-
  ym/StepZero — T45, CL1-b3 (Band0, region of BandP, step 47m-11q): the form of a step has no zeros when the root is fixed and the links of a tree have a weight.
  The vertices are numbered 0, …, m with the root m; the link i < m joins the vertex i to a vertex with a larger number (ym/TreeWt.Lf), and these links are a tree.
  h are the coordinates of the time links, y those of the links of the second slice, the first slice has the coordinates 0.
    qn_z      |q|² = 0 only for q = 0
    sm_z      a sum of numbers ≥ 0 is 0 only if every one is 0
    tree      **if h = 0 at the root, y = 0 on the tree and the covariant time curl is 0 on the tree, then h = 0 at every vertex**
    rest      **then y = 0 at every link where the time curl is 0**
    dfn       **a Σ_l |time curl|² + n Σ_(i < m) |y_i|² = 0 with a, n invertible gives h = 0 and y = 0**, the spatial part may be added
  So the form D(v, v) of the second point is definite, the hypothesis of ym/GenSwap.path.  Any unit base configuration is allowed.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.StepPt
import ym.TreeWt

namespace StepZero

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq z0 cj_nb)
open StepForm (Ix cfg tq)
open TreeWt (Lf)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (rt : Rt K O)

include rt in
theorem sq_z (x : R) (h : O.le (K.mul x x) K.zero) : x = K.zero := by
  have z : K.zero = K.mul K.zero K.zero := by lib_ring
  have a := rt x K.zero (O.le_refl _) (by rw [← z]; exact h)
  have b := rt (K.neg x) K.zero (O.le_refl _) (by
    rw [← z, show K.mul (K.neg x) (K.neg x) = K.mul x x by lib_ring]
    exact h)
  refine O.le_antisymm _ _ a (of_cert K O _ _ _ (to_sub K O _ _ b) (by lib_ring))

include rt in
/-- **the zeros of the square** -/
theorem qn_z (q : H4 R) (h : O.le (qn K q) K.zero) : q = z0 K := by
  cases q with | mk w v =>
  cases v with | mk x y z =>
  have s := TwistGap.sq0 K O
  have e : ∀ a r, O.le K.zero r → K.add (K.mul a a) r = qn K ⟨w, ⟨x, y, z⟩⟩ → a = K.zero := fun a r r0 e =>
    sq_z K O rt a (O.le_trans _ _ _ (of_cert K O _ _ _ r0 (by lib_ring)) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ e) h))
  have ew := e w (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s x) (s y)) (s z)) (by
    dsimp only [qn, nr, dot]
    try lib_ring)
  have ex := e x (K.add (K.add (K.mul w w) (K.mul y y)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s y)) (s z)) (by
    dsimp only [qn, nr, dot]
    try lib_ring)
  have ey := e y (K.add (K.add (K.mul w w) (K.mul x x)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s x)) (s z)) (by
    dsimp only [qn, nr, dot]
    try lib_ring)
  have ez := e z (K.add (K.add (K.mul w w) (K.mul x x)) (K.mul y y)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s x)) (s y)) (by
    dsimp only [qn, nr, dot]
    try lib_ring)
  rw [ew, ex, ey, ez]
  rfl

theorem two_z (a b : R) (a0 : O.le K.zero a) (b0 : O.le K.zero b) (h : O.le (K.add a b) K.zero) : O.le a K.zero ∧ O.le b K.zero :=
  ⟨O.le_trans _ _ _ (of_cert K O _ _ _ b0 (by lib_ring)) h, O.le_trans _ _ _ (of_cert K O _ _ _ a0 (by lib_ring)) h⟩

/-- **a sum of numbers ≥ 0** -/
theorem sm_z {A : Type} (f : A → R) (f0 : ∀ a, O.le K.zero (f a)) : ∀ L : List A, O.le (sm K f L) K.zero → ∀ a, a ∈ L → O.le (f a) K.zero
  | [], _, _, h => nomatch h
  | b :: L, s, a, h => by
    have t := two_z K O (f b) (sm K f L) (f0 b) (GaussSum.sm_nn K O f L (fun x _ => f0 x)) s
    cases h with
    | head => exact t.1
    | tail _ h => exact sm_z f f0 L t.2 a h

/-- a factor which can be inverted -/
theorem fac_z (a i x : R) (i0 : O.le K.zero i) (h : K.mul i a = K.one) (s : O.le (K.mul a x) K.zero) : O.le x K.zero := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ s)) ?_
  refine Eq.trans (b := K.neg (K.mul (K.mul i a) x)) ?_ (by lib_ring)
  rw [h]
  lib_ring

theorem qc_z : qc K (z0 K) = z0 K := by
  apply h4_ext <;> (dsimp only [z0, qc, ng]; try lib_ring)
theorem qa_z (q : H4 R) : qa K q (z0 K) = q := by
  cases q with | mk w v =>
  cases v
  apply h4_ext <;> (dsimp only [z0, qa, ad]; lib_ring)
theorem cj_z (a : H4 R) : cj K a (z0 K) = z0 K := by
  have e : z0 K = qa K (z0 K) (qg K (z0 K)) := by
    apply h4_ext <;> (dsimp only [z0, qa, qg, ad, ng]; lib_ring)
  rw [e, FixBase.cj_ad, FixBase.cj_ng]
  generalize cj K a (z0 K) = q
  cases q with | mk w v =>
  cases v
  apply h4_ext <;> (dsimp only [z0, qa, qg, ad, ng]; lib_ring)

include rt in
/-- a conjugate is 0 only for 0 -/
theorem cj_inj (a q : H4 R) (u : qn K a = K.one) (h : cj K a q = z0 K) : q = z0 K := by
  have e : qn K (cj K a q) = qn K q := by
    unfold cj
    rw [qn_mul, qn_mul, qn_qc, u]
    generalize qn K q = y
    lib_ring
  have z : qn K (z0 K) = K.zero := by
    dsimp only [qn, nr, dot, z0]
    lib_ring
  refine qn_z K O rt q (R2aAbs.leq K O _ _ ?_)
  rw [← e, h, z]

include rt in
theorem qc_inj (q : H4 R) (h : qc K q = z0 K) : q = z0 K := by
  have z : qn K (z0 K) = K.zero := by
    dsimp only [qn, nr, dot, z0]
    lib_ring
  refine qn_z K O rt q (R2aAbs.leq K O _ _ ?_)
  rw [← qn_qc, h, z]

section
variable (B : Ix → H4 R) (uB : ∀ i, qn K (B i) = K.one) (h y : Nat → H4 R) (s t : Nat → Nat)

/-- the covariant time curl when the first slice has the coordinates 0 -/
def Tc (l : Nat) : H4 R := lq K B (cfg h (fun _ => z0 K) y) (tq s t l)

/-- its three terms -/
theorem tc_eq (l : Nat) : Tc K B h y s t l =
    qa K (qa K (cj K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (h (t l))) (cj K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (qc K (y l))))
      (cj K (qm K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (qc K (B (Sum.inr (Sum.inr l))))) (qc K (h (s l)))) := by
  show qa K (qa K (qa K (qa K (z0 K) (cj K (B (Sum.inr (Sum.inl l))) (z0 K))) (cj K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (h (t l))))
    (cj K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (qc K (y l))))
      (cj K (qm K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (qc K (B (Sum.inr (Sum.inr l))))) (qc K (h (s l)))) = _
  rw [cj_z, FixBase.z_ad, FixBase.z_ad]

include rt uB in
/-- **along a link with y = 0 the time links vanish together** -/
theorem along (l : Nat) (hy : y l = z0 K) (e : Tc K B h y s t l = z0 K) : (h (s l) = z0 K → h (t l) = z0 K) ∧ (h (t l) = z0 K → h (s l) = z0 K) := by
  have u2 := un_mul K _ _ (uB (Sum.inr (Sum.inl l))) (uB (Sum.inl (t l)))
  have u3 := un_mul K _ _ u2 (show qn K (qc K (B (Sum.inr (Sum.inr l)))) = K.one by rw [qn_qc]; exact uB _)
  rw [tc_eq, hy, qc_z, cj_z, qa_z] at e
  constructor
  · intro z
    rw [z, qc_z, cj_z, qa_z] at e
    exact cj_inj K O rt _ _ u2 e
  · intro z
    rw [z, cj_z, FixBase.z_ad] at e
    exact qc_inj K O rt _ (cj_inj K O rt _ _ u3 e)

variable (m : Nat) (hr : h m = z0 K) (H : ∀ i, i < m → Lf (s i) (t i) i ∧ s i ≤ m ∧ t i ≤ m) (hy : ∀ i, i < m → y i = z0 K) (e : ∀ i, i < m → Tc K B h y s t i = z0 K)

include rt uB hr H hy e in
/-- **every vertex is reached** -/
theorem tree : ∀ j v, v + j = m → ∀ w, v ≤ w → w ≤ m → h w = z0 K
  | 0, v, q, w, a, b => by
    have q' : v = m := q
    rw [q'] at a
    rw [Nat.le_antisymm b a]
    exact hr
  | j + 1, v, q, w, a, b => by
    have i := tree j (v + 1) ((show v + 1 + j = v + (j + 1) by lib_nat).trans q)
    cases Nat.lt_or_ge v w with
    | inl g => exact i w g b
    | inr g =>
      rw [Nat.le_antisymm g a]
      have vm : v < m := by
        rw [← q]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) v)
      obtain ⟨f, sm', tm⟩ := H v vm
      have al := along K O rt B uB h y s t v (hy v vm) (e v vm)
      cases f with
      | inl f =>
        have r := al.2 (i _ f.2 tm)
        rw [f.1] at r
        exact r
      | inr f =>
        have r := al.1 (i _ f.2 sm')
        rw [f.1] at r
        exact r

include rt uB in
/-- **the other links** -/
theorem rest (l : Nat) (h1 : h (s l) = z0 K) (h2 : h (t l) = z0 K) (e : Tc K B h y s t l = z0 K) : y l = z0 K := by
  have u2 := un_mul K _ _ (uB (Sum.inr (Sum.inl l))) (uB (Sum.inl (t l)))
  rw [tc_eq, h1, h2, qc_z, cj_z, cj_z, qa_z, FixBase.z_ad] at e
  exact qc_inj K O rt _ (cj_inj K O rt _ _ u2 e)
end

section
variable (B : Ix → H4 R) (uB : ∀ i, qn K (B i) = K.one) (h y : Nat → H4 R) (s t : Nat → Nat) (m : Nat) (hr : h m = z0 K)
  (a n ia i' : R) (a0 : O.le K.zero a) (n0 : O.le K.zero n) (ia0 : O.le K.zero ia) (in0 : O.le K.zero i') (ha : K.mul ia a = K.one) (hn : K.mul i' n = K.one)
  (L : List Nat) (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (Tr : List Nat) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)

include rt uB hr a0 n0 ia0 in0 ha hn hL hT H in
/-- **the form of the second point has no zeros** -/
theorem dfn (X : R) (X0 : O.le K.zero X) (z : O.le (K.add (K.add (K.mul a (sm K (fun l => qn K (Tc K B h y s t l)) L)) X) (K.mul n (sm K (fun i => qn K (y i)) Tr))) K.zero) :
    (∀ v, v ≤ m → h v = z0 K) ∧ ∀ l, l ∈ L → y l = z0 K := by
  have s1 := GaussSum.sm_nn K O (fun l => qn K (Tc K B h y s t l)) L (fun _ _ => qn0 K O _)
  have s2 := GaussSum.sm_nn K O (fun i => qn K (y i)) Tr (fun _ _ => qn0 K O _)
  have z1 := two_z K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ a0 s1) X0) (O.mul_nonneg _ _ n0 s2) z
  have z2 := two_z K O _ _ (O.mul_nonneg _ _ a0 s1) X0 z1.1
  have tc : ∀ l, l ∈ L → Tc K B h y s t l = z0 K := fun l hl => qn_z K O rt _ (sm_z K O (fun l => qn K (Tc K B h y s t l)) (fun _ => qn0 K O _) L (fac_z K O a ia _ ia0 ha z2.1) l hl)
  have ty : ∀ i, i < m → y i = z0 K := fun i hi => qn_z K O rt _ (sm_z K O (fun i => qn K (y i)) (fun _ => qn0 K O _) Tr (fac_z K O n i' _ in0 hn z1.2) i (hT i hi).2)
  have all : ∀ v, v ≤ m → h v = z0 K := fun v hv => tree K O rt B uB h y s t m hr (fun i hi => ⟨H i hi, hL i (hT i hi).1⟩) ty (fun i hi => tc i (hT i hi).1) m 0 (Nat.zero_add m) v (Nat.zero_le v) hv
  exact ⟨all, fun l hl => rest K O rt B uB h y s t l (all _ (hL l hl).1) (all _ (hL l hl).2) (tc l hl)⟩
end

end StepZero
#print axioms StepZero.sq_z
#print axioms StepZero.qn_z
#print axioms StepZero.two_z
#print axioms StepZero.sm_z
#print axioms StepZero.fac_z
#print axioms StepZero.qc_z
#print axioms StepZero.qa_z
#print axioms StepZero.cj_z
#print axioms StepZero.cj_inj
#print axioms StepZero.qc_inj
#print axioms StepZero.tc_eq
#print axioms StepZero.along
#print axioms StepZero.tree
#print axioms StepZero.rest
#print axioms StepZero.dfn
