/-
  ym/LinBd — T45, CL1-b3 (Band0, region of BandP, step 47m-11y): bounds for the linear functions of the exchange on the points of the lattice.
    su       Σ_(i < n) c_i y_i is bounded for all |c_i| ≤ 1
    li       **a linear function on vectors with d coordinates is bounded on the vectors with coordinates between −1 and 1**
    fam      finitely many bounds have a common one
    ph1      the coordinates of a point of unit quaternions are between −1 and 1
  Lean 4 core only, no axioms.
-/
import ym.PtVec

namespace LinBd

open YMChain UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open QBinom hiding sumN
open PsdSos (sumN)
open RadMom (ab ab_add ab_nn)
open VecSol (Vc Ln co)
open BoxPt (th pv dm)
open PtVec (pk jn ph Pt pv_pk)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ab_mo (x b c : R) (h : ab K O x b) (g : O.le b c) : ab K O x c := ⟨O.le_trans _ _ _ h.1 g, O.le_trans _ _ _ h.2 g⟩
theorem ab_ng (x b : R) (h : ab K O x b) : ab K O (K.neg x) b := ⟨h.2, by
  rw [show K.neg (K.neg x) = x by lib_ring]
  exact h.1⟩
theorem ab_ex (z : R) : ∃ b, O.le K.zero b ∧ ab K O z b := by
  cases O.le_total K.zero z with
  | inl h => exact ⟨z, h, O.le_refl _, O.le_trans _ _ _ (of_cert K O _ _ _ h (by lib_ring)) h⟩
  | inr h =>
    have g : O.le K.zero (K.neg z) := of_cert K O _ _ _ (to_sub K O _ _ h) (by lib_ring)
    exact ⟨K.neg z, g, O.le_trans _ _ _ h g, O.le_refl _⟩

/-- a number between −1 and 1 times a fixed one -/
theorem ab_m1 (c y b : R) (h : ab K O c K.one) (g : ab K O y b) : ab K O (K.mul c y) (K.add b b) := by
  have b0 := ab_nn K O y b g
  have h1 := to_sub K O _ _ h.1
  have h2 := to_sub K O _ _ h.2
  have g1 := to_sub K O _ _ g.1
  have g2 := to_sub K O _ _ g.2
  have p1 := O.mul_nonneg _ _ h1 g1
  have p4' := O.mul_nonneg _ _ h2 g2
  have p3 := O.mul_nonneg _ _ h1 g2
  have p2' := O.mul_nonneg _ _ h2 g1
  have half : ∀ z, O.le K.zero (K.add z z) → O.le K.zero z := fun z hz => by
    cases O.le_total K.zero z with
    | inl a => exact a
    | inr a => exact O.le_trans _ _ _ hz (of_cert K O _ _ _ (to_sub K O _ _ a) (by lib_ring))
  have q1 : O.le K.zero (K.add (K.add b (K.neg (K.mul c y))) (K.add b (K.neg (K.mul c y)))) :=
    Eq.mp (congrArg (O.le K.zero) (by lib_ring)) (nn_add K O _ _ p3 p2')
  have q2 : O.le K.zero (K.add (K.add b (K.mul c y)) (K.add b (K.mul c y))) :=
    Eq.mp (congrArg (O.le K.zero) (by lib_ring)) (nn_add K O _ _ p1 p4')
  exact ⟨of_cert K O _ _ _ (nn_add K O _ _ (half _ q1) b0) (by lib_ring), of_cert K O _ _ _ (nn_add K O _ _ (half _ q2) b0) (by lib_ring)⟩

/-- **a sum with bounded coefficients** -/
theorem su : ∀ (n : Nat) (y : Nat → R), ∃ B, O.le K.zero B ∧ ∀ c : Nat → R, (∀ i, ab K O (c i) K.one) → ab K O (sumN K (fun i => K.mul (c i) (y i)) n) B
  | 0, _ => ⟨K.zero, O.le_refl _, fun _ _ => ⟨O.le_refl _, R2aAbs.leq K O _ _ (by
      show K.neg K.zero = K.zero
      lib_ring)⟩⟩
  | n + 1, y => by
    obtain ⟨B, B0, h⟩ := su n (fun i => y (i + 1))
    obtain ⟨b, b0, g⟩ := ab_ex K O (y 0)
    exact ⟨K.add (K.add b b) B, nn_add K O _ _ (nn_add K O _ _ b0 b0) B0, fun c hc => ab_add K O _ _ _ _ (ab_m1 K O _ _ _ (hc 0) g) (h (fun i => c (i + 1)) (fun i => hc (i + 1)))⟩

/-- **a linear function on bounded vectors** -/
theorem li (d : Nat) (f : Vc R d → R) (hf : Ln K d f) : ∃ B, O.le K.zero B ∧ ∀ x, (∀ i, ab K O (co K d x i) K.one) → ab K O (f x) B := by
  obtain ⟨B, B0, h⟩ := su K O d (fun i => f (VecSol.E K d i))
  refine ⟨B, B0, fun x hx => ?_⟩
  rw [VecSol.lin K d f hf x]
  exact h _ hx

/-- **a common bound for finitely many** -/
theorem fam (P : Nat → R → Prop) (mo : ∀ t b c, P t b → O.le b c → P t c) (h : ∀ t, ∃ b, O.le K.zero b ∧ P t b) : ∀ n, ∃ b, O.le K.zero b ∧ ∀ t, t < n → P t b
  | 0 => ⟨K.zero, O.le_refl _, fun t g => absurd g (Nat.not_lt_zero t)⟩
  | n + 1 => by
    obtain ⟨b, b0, hb⟩ := fam P mo h n
    obtain ⟨c, c0, hc⟩ := h n
    refine ⟨K.add b c, nn_add K O _ _ b0 c0, fun t g => ?_⟩
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with
    | inl e =>
      rw [e]
      exact mo n c _ hc (of_cert K O _ _ _ b0 (by lib_ring))
    | inr g' => exact mo t b _ (hb t g') (of_cert K O _ _ _ c0 (by lib_ring))

/-! ## the coordinates of a point -/

theorem pk_b (Z : R → Prop) (z0' : Z K.zero) : ∀ N (f : Nat → V3 R), (∀ j, Z (f j).x ∧ Z (f j).y ∧ Z (f j).z) → ∀ i, Z (co K (th N) (pk N f) i)
  | 0, _, _, _ => z0'
  | _ + 1, _, h, 0 => (h 0).1
  | _ + 1, _, h, 1 => (h 0).2.1
  | _ + 1, _, h, 2 => (h 0).2.2
  | N + 1, f, h, i + 3 => pk_b Z z0' N (fun j => f (j + 1)) (fun j => h (j + 1)) i
theorem jn_b (Z : V3 R → Prop) : ∀ n (f g : Nat → V3 R), (∀ j, Z (f j)) → (∀ j, Z (g j)) → ∀ j, Z (jn n f g j)
  | 0, _, _, _, hg, j => hg j
  | _ + 1, _, _, hf, _, 0 => hf 0
  | n + 1, f, g, hf, hg, j + 1 => jn_b Z n (fun i => f (i + 1)) g (fun i => hf (i + 1)) hg j

variable (rt : Rt K O) (h1 : O.le K.zero K.one)

include rt h1 in
theorem un1 (q : H4 R) (u : qn K q = K.one) : ab K O q.v.x K.one ∧ ab K O q.v.y K.one ∧ ab K O q.v.z K.one := by
  have s := TwistGap.sq0 K O
  have b : ∀ a r, O.le K.zero r → K.add (K.mul a a) r = qn K q → ab K O a K.one := fun a r r0 e => by
    have l : O.le (K.mul a a) (K.mul K.one K.one) := by
      rw [K.one_mul, ← u, ← e]
      exact of_cert K O _ _ _ r0 (by lib_ring)
    exact ⟨rt _ _ h1 l, rt _ _ h1 (by
      rw [show K.mul (K.neg a) (K.neg a) = K.mul a a by lib_ring]
      exact l)⟩
  cases q with | mk w v =>
  cases v with | mk x y z =>
  exact ⟨b x (K.add (K.add (K.mul w w) (K.mul y y)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s y)) (s z)) (by
      dsimp only [qn, nr, dot]
      lib_ring),
    b y (K.add (K.add (K.mul w w) (K.mul x x)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s x)) (s z)) (by
      dsimp only [qn, nr, dot]
      lib_ring),
    b z (K.add (K.add (K.mul w w) (K.mul x x)) (K.mul y y)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s x)) (s y)) (by
      dsimp only [qn, nr, dot]
      lib_ring)⟩

include rt h1 in
/-- **the coordinates of a point of unit quaternions** -/
theorem ph1 (nl m : Nat) (u : Pt R) (uh : ∀ v, qn K (u.h v) = K.one) (ug : ∀ l, qn K (u.g l) = K.one) (i : Nat) : ab K O (co K (dm nl m) (ph nl m u) i) K.one :=
  pk_b K (fun z => ab K O z K.one) ⟨h1, by
    rw [show K.neg K.zero = K.zero by lib_ring]
    exact h1⟩ (nl + m) _ (jn_b (fun v => ab K O v.x K.one ∧ ab K O v.y K.one ∧ ab K O v.z K.one) nl _ _ (fun l => un1 K O rt h1 _ (ug l)) (fun v => un1 K O rt h1 _ (uh v))) i

end LinBd
#print axioms LinBd.ab_mo
#print axioms LinBd.ab_ng
#print axioms LinBd.ab_ex
#print axioms LinBd.ab_m1
#print axioms LinBd.su
#print axioms LinBd.li
#print axioms LinBd.fam
#print axioms LinBd.pk_b
#print axioms LinBd.jn_b
#print axioms LinBd.un1
#print axioms LinBd.ph1
