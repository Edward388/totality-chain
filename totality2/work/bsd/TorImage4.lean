/-
  bsd/TorImage4.lean — T39 goal G906a4-3d2f-3: the image dichotomy for y² = x³ − n²x. The descent image of a reduced
  point P = (u/d², v/d³) is the class of (u, u − nd², u + nd²) modulo squares. If it equals the image of a 2-torsion
  point T, the reduced model P′ of P + T (bsd/TorShift0, bsd/TorShiftN) has trivial image:
      T = (0, 0):   −u, −n(u − nd²),  n(u + nd²)  squares  ⇒  p′, p′ − nD², p′ + nD² squares   (img0)
      T = (m, 0):   mu, 2(u − md²),   2m(u + md²) squares  ⇒  p′, p′ − mD², p′ + mD² squares   (imgT)
  using p′u = −n²d²D², resp. p′(u − md²) = m(u + md²)D², and square division (bsd/Assemble3 isq_dvd).
  tr_of_sel: if every point has the trivial image or one of the three torsion images (the 2-Selmer input), then the
  translation hypothesis tr of HalfDesc2.no_point2 holds with L = 2(N² + 1)N², N = |n|.
    ne3, img0, imgT, TrivImg, Cls0, ClsT, one_le_L, n4_le_L, tr_of_sel
  Lean 4 core plus bsd/TorShiftN, bsd/Assemble3.
-/
import bsd.TorShiftN
import bsd.Assemble3

namespace TorImage4
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge HalfDesc TorShift0 TorShiftN

theorem ne3 (x y z : Int) (h : x * (y * z) ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 :=
  ⟨fun e => h (by rw [e]; lib_int), fun e => h (by rw [e]; lib_int), fun e => h (by rw [e]; lib_int)⟩

/-- **Translation by (0,0).** -/
theorem img0 (n u p d D : Int) (hn : n ≠ 0) (hu : u ≠ 0) (hd : d ≠ 0) (hD : D ≠ 0)
    (hrel : p * u = -(n * n) * (d * d) * (D * D)) (a b c : Int)
    (ha : a * a = -u) (hb : b * b = -n * (u - n * (d * d))) (hc : c * c = n * (u + n * (d * d))) :
    ∃ α β γ : Int, α * α = p ∧ α ≠ 0 ∧ β * β = α * α - n * (D * D) ∧ γ * γ = α * α + n * (D * D) := by
  have ha0 : a ≠ 0 := fun e => hu (by
    have h0 : -u = 0 := by rw [← ha, e]; rfl
    calc u = -(-u) := by lib_int
      _ = 0 := by rw [h0]; rfl)
  have hp0 : p ≠ 0 := fun e => by
    have h1 : -(n * n) * (d * d) * (D * D) ≠ 0 :=
      SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (fun e2 => SqClass.mul_ne_zero' hn hn (by
        calc n * n = -(-(n * n)) := by lib_int
          _ = 0 := by rw [e2]; rfl)) (SqClass.mul_ne_zero' hd hd)) (SqClass.mul_ne_zero' hD hD)
    apply h1
    rw [← hrel, e]; lib_int
  obtain ⟨α, _, hα⟩ := Assemble3.isq_dvd a (n * d * D) p ha0 (by
    calc n * d * D * (n * d * D) = -(-(n * n) * (d * d) * (D * D)) := by lib_int
      _ = -(p * u) := by rw [hrel]
      _ = a * a * p := by rw [ha]; lib_int)
  obtain ⟨β, _, hβ⟩ := Assemble3.isq_dvd a (D * c) (p - n * (D * D)) ha0 (by
    calc D * c * (D * c) = D * D * (c * c) := by lib_int
      _ = D * D * (n * (u + n * (d * d))) := by rw [hc]
      _ = -(-(n * n) * (d * d) * (D * D)) + n * (D * D) * u := by lib_int
      _ = -(p * u) + n * (D * D) * u := by rw [hrel]
      _ = a * a * (p - n * (D * D)) := by rw [ha]; lib_int)
  obtain ⟨γ, _, hγ⟩ := Assemble3.isq_dvd a (D * b) (p + n * (D * D)) ha0 (by
    calc D * b * (D * b) = D * D * (b * b) := by lib_int
      _ = D * D * (-n * (u - n * (d * d))) := by rw [hb]
      _ = -(-(n * n) * (d * d) * (D * D)) - n * (D * D) * u := by lib_int
      _ = -(p * u) - n * (D * D) * u := by rw [hrel]
      _ = a * a * (p + n * (D * D)) := by rw [ha]; lib_int)
  refine ⟨α, β, γ, hα, fun e => hp0 (by rw [← hα, e]; rfl), ?_, ?_⟩
  · rw [hα]; exact hβ
  · rw [hα]; exact hγ

/-- **Translation by (m,0).** -/
theorem imgT (m u p d D : Int) (hw : u - m * (d * d) ≠ 0) (hw' : u + m * (d * d) ≠ 0) (hm : m ≠ 0) (hD : D ≠ 0)
    (hrel : p * (u - m * (d * d)) = m * (u + m * (d * d)) * (D * D)) (a b c : Int)
    (ha : a * a = m * u) (hb : b * b = 2 * (u - m * (d * d))) (hc : c * c = 2 * m * (u + m * (d * d))) :
    ∃ α β γ : Int, α * α = p ∧ α ≠ 0 ∧ β * β = α * α - m * (D * D) ∧ γ * γ = α * α + m * (D * D) := by
  have h2 : (2 : Int) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  have hb0 : b ≠ 0 := fun e => SqClass.mul_ne_zero' h2 hw (by rw [← hb, e]; rfl)
  have hp0 : p ≠ 0 := fun e => SqClass.mul_ne_zero' (SqClass.mul_ne_zero' hm hw') (SqClass.mul_ne_zero' hD hD)
    (by rw [← hrel, e]; lib_int)
  obtain ⟨α, _, hα⟩ := Assemble3.isq_dvd b (c * D) p hb0 (by
    calc c * D * (c * D) = 2 * (m * (u + m * (d * d)) * (D * D)) := by rw [show c * D * (c * D) = c * c * (D * D) by lib_int, hc]; lib_int
      _ = 2 * (p * (u - m * (d * d))) := by rw [hrel]
      _ = b * b * p := by rw [hb]; lib_int)
  obtain ⟨β, _, hβ⟩ := Assemble3.isq_dvd b (2 * m * d * D) (p - m * (D * D)) hb0 (by
    calc 2 * m * d * D * (2 * m * d * D) = 2 * (m * (u + m * (d * d)) * (D * D)) - 2 * (m * (D * D) * (u - m * (d * d))) := by lib_int
      _ = 2 * (p * (u - m * (d * d))) - 2 * (m * (D * D) * (u - m * (d * d))) := by rw [hrel]
      _ = b * b * (p - m * (D * D)) := by rw [hb]; lib_int)
  obtain ⟨γ, _, hγ⟩ := Assemble3.isq_dvd b (2 * D * a) (p + m * (D * D)) hb0 (by
    calc 2 * D * a * (2 * D * a) = 4 * (D * D) * (a * a) := by lib_int
      _ = 2 * (m * (u + m * (d * d)) * (D * D)) + 2 * (m * (D * D) * (u - m * (d * d))) := by rw [ha]; lib_int
      _ = 2 * (p * (u - m * (d * d))) + 2 * (m * (D * D) * (u - m * (d * d))) := by rw [hrel]
      _ = b * b * (p + m * (D * D)) := by rw [hb]; lib_int)
  refine ⟨α, β, γ, hα, fun e => hp0 (by rw [← hα, e]; rfl), ?_, ?_⟩
  · rw [hα]; exact hβ
  · rw [hα]; exact hγ

/-- the trivial descent image (the conclusion asked by HalfDesc2.no_point2) -/
def TrivImg (n : Int) (P : Pt) : Prop :=
  ∃ α β γ : Int, α * α = P.u ∧ α ≠ 0 ∧ β * β = α * α - n * (Int.ofNat P.d * Int.ofNat P.d) ∧
    γ * γ = α * α + n * (Int.ofNat P.d * Int.ofNat P.d)

/-- the image of (0,0) -/
def Cls0 (n : Int) (P : Pt) : Prop :=
  ∃ a b c : Int, a * a = -P.u ∧ b * b = -n * (P.u - n * (Int.ofNat P.d * Int.ofNat P.d)) ∧
    c * c = n * (P.u + n * (Int.ofNat P.d * Int.ofNat P.d))

/-- the image of (m,0) -/
def ClsT (m : Int) (P : Pt) : Prop :=
  ∃ a b c : Int, a * a = m * P.u ∧ b * b = 2 * (P.u - m * (Int.ofNat P.d * Int.ofNat P.d)) ∧
    c * c = 2 * m * (P.u + m * (Int.ofNat P.d * Int.ofNat P.d))

theorem one_le_L (N : Nat) (hN : 1 ≤ N) : 1 ≤ 2 * (N * N + 1) * (N * N) :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.succ_le_succ (Nat.zero_le _)))
    (Nat.mul_le_mul hN hN)

theorem n4_le_L (N : Nat) : N * N * (N * N) ≤ 2 * (N * N + 1) * (N * N) := by
  refine Nat.mul_le_mul ?_ (Nat.le_refl _)
  have h := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.le_refl (N * N + 1))
  rw [Nat.one_mul] at h
  exact Nat.le_trans (Nat.le_succ _) h

/-- the three factors of the curve are nonzero -/
theorem fac_ne (n m : Int) (hm : m * m = n * n) (P : Pt) (hP : NT n P) :
    P.u ≠ 0 ∧ P.u - m * (Int.ofNat P.d * Int.ofNat P.d) ≠ 0 ∧ P.u + m * (Int.ofNat P.d * Int.ofNat P.d) ≠ 0 := by
  match P, hP with
  | ⟨u, d, v⟩, ⟨_, _, hv, hv0⟩ =>
    apply ne3
    have h := SqClass.mul_ne_zero' hv0 hv0
    rw [hv] at h
    show u * ((u - m * (Int.ofNat d * Int.ofNat d)) * (u + m * (Int.ofNat d * Int.ofNat d))) ≠ 0
    have e : u * ((u - m * (Int.ofNat d * Int.ofNat d)) * (u + m * (Int.ofNat d * Int.ofNat d)))
        = u * (u * u - m * m * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d))) := by lib_int
    rw [e, hm]; exact h

/-- **The translation hypothesis of no_point2 from the 2-Selmer dichotomy.** -/
theorem tr_of_sel (n : Int) (hn : n ≠ 0)
    (sel : ∀ P, NT n P → TrivImg n P ∨ Cls0 n P ∨ ClsT n P ∨ ClsT (-n) P) :
    ∀ P, NT n P → ∃ P', NT n P' ∧ mu P' ≤ 2 * (n.natAbs * n.natAbs + 1) * (n.natAbs * n.natAbs) * mu P ∧
      ∃ α β γ : Int, α * α = P'.u ∧ α ≠ 0 ∧
        β * β = α * α - n * (Int.ofNat P'.d * Int.ofNat P'.d) ∧ γ * γ = α * α + n * (Int.ofNat P'.d * Int.ofNat P'.d) := by
  intro P hP
  have hN := one_le_abs n hn
  have hnm : n * n = n * n := rfl
  have hnm' : (-n) * (-n) = n * n := by lib_int
  have hm' : -n ≠ 0 := fun e => hn (by
    calc n = -(-n) := by lib_int
      _ = 0 := by rw [e]; rfl)
  match sel P hP with
  | Or.inl h => exact ⟨P, hP, by
      have h1 := Nat.mul_le_mul (one_le_L _ hN) (Nat.le_refl (mu P))
      rw [Nat.one_mul] at h1
      exact h1, h⟩
  | Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩) =>
    obtain ⟨P', hP', hle, hrel⟩ := shift0 n hn P hP
    have hu := (fac_ne n n hnm P hP).1
    exact ⟨P', hP', Nat.le_trans hle (Nat.mul_le_mul (n4_le_L _) (Nat.le_refl _)),
      img0 n P.u P'.u _ _ hn hu (RedPt.ne_of_pos hP.1) (RedPt.ne_of_pos hP'.1) hrel a b c ha hb hc⟩
  | Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)) =>
    obtain ⟨P', hP', hle, hrel⟩ := shiftT n n hnm hn P hP
    have hf := fac_ne n n hnm P hP
    exact ⟨P', hP', hle, imgT n P.u P'.u _ _ hf.2.1 hf.2.2 hn (RedPt.ne_of_pos hP'.1) hrel a b c ha hb hc⟩
  | Or.inr (Or.inr (Or.inr ⟨a, b, c, ha, hb, hc⟩)) =>
    obtain ⟨P', hP', hle, hrel⟩ := shiftT n (-n) hnm' hn P hP
    have hf := fac_ne n (-n) hnm' P hP
    obtain ⟨α, β, γ, h1, h2, h3, h4⟩ :=
      imgT (-n) P.u P'.u _ _ hf.2.1 hf.2.2 hm' (RedPt.ne_of_pos hP'.1) hrel a b c ha hb hc
    refine ⟨P', hP', hle, α, γ, β, h1, h2, ?_, ?_⟩
    · rw [h4]; lib_int
    · rw [h3]; lib_int

end TorImage4

#print axioms TorImage4.ne3
#print axioms TorImage4.img0
#print axioms TorImage4.imgT
#print axioms TorImage4.one_le_L
#print axioms TorImage4.n4_le_L
#print axioms TorImage4.fac_ne
#print axioms TorImage4.tr_of_sel
