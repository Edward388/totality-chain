/-
  ym/GridAll — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 27): the choice of the parameters in ym/LinkNa, and
  n links.
    ar, et0    the archimedean choices
    one_ex     **for t < 1, F and ζ₁ > 0 there are a degree and a grid such that every exact sum of at least that degree and the grid with one
               constant weight agree on every f, 0 ≤ f ≤ F, f ≤ ε outside the small set, Os t τ ε₂ f, up to the factor τ² κ and the error
               8 κ (ε + ε₂) + ζ₁**
    Cd         the conditions for a function of n links, one link at a time
    n_ex       the same for n links, with the factor (τ² κ)^n and the error En
    en_sm      En is as small as we like when ε, ε₂ and ζ₁ are
  The factor κ > 1 comes from the density of the coordinates on the small set and does not go to 1 when only the grid is refined.
  The conditions Cd are not proved here for the kernel of a slice.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkNa

namespace GridAll

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpPick GridBe GridCnt GridPt GridCon GridIv LinkNr
open YMChain (Pos)
open CubeMono (I)
open SliceGp (Un unG Cf)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open GqPoly (dk)
open NaProd (Na Pn En na_n wB lB fB)

theorem e80 : ratO.le ratR.zero e8 := by
  have o2 := nn_add ratR ratO _ _ LimLe.one_pos.1 LimLe.one_pos.1
  exact ratO.mul_nonneg _ _ o2 (ratO.mul_nonneg _ _ o2 o2)

theorem ar (x y : Q) (hy : Pos ratR ratO y) : ∃ n, 1 ≤ n ∧ ratO.le x (ratR.mul (cN ratR n) y) := by
  obtain ⟨n, hn⟩ := UpperRat.harchQ y x hy.1 hy.2
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  have a : ratO.le x (ratR.mul (cN ratR n) y) := by
    cases ratO.le_total x (ratR.mul (cN ratR n) y) with
    | inl h => exact h
    | inr h => exact absurd h hn
  have k : ratO.le (cN ratR n) (cN ratR (n + 1)) := cn_le (Nat.le_succ n)
  have b := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ k) hy.1
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) b) (by lib_ring)

/-- 1 ≤ cN n -/
theorem c1 (n : Nat) (hn : 1 ≤ n) : ratO.le ratR.one (cN ratR n) := by
  have t := cn_le hn
  rw [n1] at t
  exact t

/-- a smaller small set, on which the bump is above r -/
theorem et0 (η r : Q) (e0 : Pos ratR ratO η) (hr : Pos ratR ratO (ratR.add ratR.one (ratR.neg r))) :
    ∃ (c : Nat) (η0 : Q), 1 ≤ c ∧ Pos ratR ratO η0 ∧ ratR.mul (cN ratR c) η0 = η ∧ Pos ratR ratO (ratR.add (Bq η0) (ratR.neg r)) := by
  have ee := B2Box.pos_mul ratR ratO _ _ e0 e0
  obtain ⟨c, hc, h⟩ := ar (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add (ratR.mul η η) (ratR.mul η η))) _ hr
  have cp : Pos ratR ratO (cN ratR c) := BallMass.pos_up _ _ LimLe.one_pos (c1 c hc)
  have i0 := SphPos.inv_pos _ cp
  have i1 : ratR.mul (cN ratR c) (invQ (cN ratR c)) = ratR.one := LibRat.mul_invQ _ cp.2
  have h2 := ratO.mul_nonneg _ _ i0.1 (to_sub ratR ratO _ _ h)
  have h1 := ratO.mul_nonneg _ _ i0.1 (to_sub ratR ratO _ _ (c1 c hc))
  refine ⟨c, ratR.mul η (invQ (cN ratR c)), hc, B2Box.pos_mul ratR ratO _ _ e0 i0, ?_, ?_⟩
  · have e : ratR.mul (cN ratR c) (ratR.mul η (invQ (cN ratR c))) = ratR.mul η (ratR.mul (cN ratR c) (invQ (cN ratR c))) := by
      generalize invQ (cN ratR c) = i
      generalize cN ratR c = x
      lib_ring
    rw [e, i1, ratR.mul_comm, ratR.one_mul]
  · refine BallMass.pos_up _ _ (B2Box.pos_mul ratR ratO _ _ ee i0) ?_
    generalize invQ (cN ratR c) = i at i0 i1 h1 h2 ⊢
    generalize cN ratR c = x at i1 h1 h2
    have e2 : ratR.mul i (ratR.add (ratR.mul x (ratR.add ratR.one (ratR.neg r))) (ratR.neg (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add (ratR.mul η η) (ratR.mul η η))))) =
        ratR.add (ratR.mul (ratR.mul x i) (ratR.add ratR.one (ratR.neg r))) (ratR.neg (ratR.mul i (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add (ratR.mul η η) (ratR.mul η η))))) := by lib_ring
    have e3 : ratR.mul i (ratR.add x (ratR.neg ratR.one)) = ratR.add (ratR.mul x i) (ratR.neg i) := by lib_ring
    rw [e2, i1] at h2
    rw [e3, i1] at h1
    have k := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ee.1 i0.1) h1
    unfold Bq
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h2 (nn_add ratR ratO _ _ k (nn_add ratR ratO _ _ k k))) (by lib_ring)

section
variable (η δ μ l C1 κ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ))) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)
    (hC : cu p C1 = cu q (ratR.add ratR.one (ratR.add δ (ratR.add δ δ)))) (hκ : ratO.le C1 (ratR.mul κ (ratR.add ratR.one (ratR.neg δ)))) (κ1 : ratO.le ratR.one κ)
    (t F ζ1 : Q) (t0 : ratO.le ratR.zero t) (ht : Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul l (ratR.add ratR.one t))))) (F0 : ratO.le ratR.zero F) (z1 : Pos ratR ratO ζ1)

include e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 t0 ht F0 z1 in
/-- **one link** -/
theorem one_ex : ∃ (E0 a : Nat) (h : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∀ τ : Q, ratO.le ratR.one τ → ∃ b, ratO.le ratR.zero b ∧ ratO.le (I ratR (fun _ => b) (t3 (a * 8)) (fun _ => ratR.one)) e8 ∧
      ∀ (f : Un ratR → Q) (ε ε2 : Q), (∀ x, ratO.le ratR.zero (f x)) → (∀ x, ratO.le (f x) F) → (∀ x, Sm η x.1 ∨ ratO.le (f x) ε) →
        ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → Os t τ ε2 f →
        Na w1 l1 (fun _ => b) (t3 (a * 8)) (gu η h) (ratR.mul (ratR.mul τ τ) κ) (ratR.add (ratR.mul (ratR.mul e8 κ) (ratR.add ε ε2)) ζ1) f := by
  have r0 := ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ LimLe.one_pos.1 t0)
  obtain ⟨c, η0, hc, e00, ec, hr⟩ := et0 η _ e0 ht
  have B0' : Pos ratR ratO (Bq η0) := BallMass.pos_up _ _ hr (of_cert ratR ratO _ _ _ r0 (by lib_ring))
  obtain ⟨M1, _, hz⟩ := GridIn.z_ex 0 c η0 _ F (ratR.mul ζ1 (ratR.add ratR.one (ratR.neg δ))) r0 B0' hr F0 (B2Box.pos_mul ratR ratO _ _ z1 d1)
  obtain ⟨M, hM1, hM⟩ := gd_ex M1 η δ e0 d0 h3
  obtain ⟨s, s0, H⟩ := LinkNa.na M η δ μ l C1 κ p q e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hM hC hκ κ1
  obtain ⟨k, hk, hs⟩ := ar (ratR.mul (cN ratR p) η0) s s0
  have hq := Nat.le_trans hp hpq
  have ha0 : 1 ≤ q * k := Nat.le_trans hk (Nat.le_trans (Nat.le_of_eq (Nat.one_mul k).symm) (Nat.mul_le_mul_right k hq))
  have cp : Pos ratR ratO (cN ratR (q * k)) := BallMass.pos_up _ _ LimLe.one_pos (c1 _ ha0)
  have i0 := SphPos.inv_pos _ cp
  have i1 : ratR.mul (cN ratR (q * k)) (invQ (cN ratR (q * k))) = ratR.one := LibRat.mul_invQ _ cp.2
  have kq : ratO.le (cN ratR k) (cN ratR (q * k)) := cn_le (Nat.le_trans (Nat.le_of_eq (Nat.one_mul k).symm) (Nat.mul_le_mul_right k hq))
  have g0 : Ah η0 (ratR.mul η0 (invQ (cN ratR (q * k)))) (q * k) := by
    show ratR.mul (cN ratR (q * k)) (ratR.mul η0 (invQ (cN ratR (q * k)))) = η0
    generalize invQ (cN ratR (q * k)) = i at i1 ⊢
    generalize cN ratR (q * k) = x at i1 ⊢
    have e : ratR.mul x (ratR.mul η0 i) = ratR.mul η0 (ratR.mul x i) := by lib_ring
    rw [e, i1, ratR.mul_comm, ratR.one_mul]
  have h0 := ratO.mul_nonneg _ _ e00.1 i0.1
  have hps : ratO.le (ratR.mul (cN ratR p) (ratR.mul η0 (invQ (cN ratR (q * k))))) s := by
    have a1 := ratO.mul_nonneg _ _ i0.1 (to_sub ratR ratO _ _ hs)
    have a2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i0.1 (to_sub ratR ratO _ _ kq)) s0.1
    generalize invQ (cN ratR (q * k)) = i at i1 a1 a2 ⊢
    generalize cN ratR (q * k) = x at i1 a2
    have e : ratR.mul (ratR.mul i (ratR.add x (ratR.neg (cN ratR k)))) s = ratR.add (ratR.mul (ratR.mul x i) s) (ratR.neg (ratR.mul (ratR.mul i (cN ratR k)) s)) := by lib_ring
    rw [e, i1] at a2
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 a2) (by lib_ring)
  generalize ratR.mul η0 (invQ (cN ratR (q * k))) = h at g0 h0 hps
  have g : Ah η h (c * (q * k)) := by
    show ratR.mul (cN ratR (c * (q * k))) h = η
    rw [SU2CharExp.cN_mul, ratR.mul_assoc]
    exact (congrArg (ratR.mul (cN ratR c)) g0).trans ec
  have hac : q * k ≤ c * (q * k) := Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hc)
  have hη : ratO.le h η := by
    have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (c1 _ (Nat.le_trans ha0 hac))) h0
    have g' : ratR.mul (cN ratR (c * (q * k))) h = η := g
    rw [← g']
    exact of_cert ratR ratO _ _ _ a (by lib_ring)
  refine ⟨dk 4 (M + M), c * (q * k), h, fun E w1 l1 hE w0 I1 hq' τ t1 => ?_⟩
  obtain ⟨b, b0, b8, hb⟩ := H h (c * (q * k)) (4 * c * k) h0 g hη (show c * (q * k) * 8 = 2 * q * (4 * c * k) by lib_nat) hps E w1 l1 hE w0 I1 hq' τ t1
  refine ⟨b, b0, b8, fun f ε ε2 f0 fF hsm ε0 ε20 o => ?_⟩
  refine hb f t ε ε2 _ F ζ1 f0 fF hsm ε0 ε20 (pw_m _ _ r0 (ratO.le_refl _) (M + M)).2 z1.1 o (fun s s0 hs => (pw_m _ _ s0 hs (M + M)).1) ?_
  rw [← ratR.mul_assoc]
  exact hz M hM1 η h _ _ h0 g g0 hac (Nat.le_refl _)

/-- the conditions, one link at a time -/
def Cd (η t τ ε ε2 : Q) : (n : Nat) → (Cf ratR n → Q) → Prop
  | 0, _ => True
  | n + 1, F => (∀ y, (∀ x, Sm η x.1 ∨ ratO.le (F (x, y)) ε) ∧ Os t τ ε2 (fun x => F (x, y))) ∧ ∀ x, Cd η t τ ε ε2 n (fun y => F (x, y))

theorem pn {B : Type} (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w' : B → Q) (l' : List B) (φ : B → Un ratR) (η t τ ε ε2 F σ e : Q)
    (hb : ∀ f : Un ratR → Q, (∀ x, ratO.le ratR.zero (f x)) → (∀ x, ratO.le (f x) F) → (∀ x, Sm η x.1 ∨ ratO.le (f x) ε) → Os t τ ε2 f → Na w1 l1 w' l' φ σ e f) :
    ∀ n (G : Cf ratR n → Q), (∀ x, ratO.le ratR.zero (G x)) → (∀ x, ratO.le (G x) F) → Cd η t τ ε ε2 n G → Pn w1 l1 w' l' φ σ e n G
  | 0, _, _, _, _ => trivial
  | n + 1, G, G0, GF, h => ⟨fun y => hb _ (fun x => G0 (x, y)) (fun x => GF (x, y)) (h.1 y).1 (h.1 y).2,
      fun x => pn w1 l1 w' l' φ η t τ ε ε2 F σ e hb n (fun y => G (x, y)) (fun y => G0 (x, y)) (fun y => GF (x, y)) (h.2 x)⟩

include e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 t0 ht F0 z1 in
/-- **n links** -/
theorem n_ex : ∃ (E0 a : Nat) (h : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∀ τ : Q, ratO.le ratR.one τ → ∃ b, ratO.le ratR.zero b ∧
      ∀ (n : Nat) (G : Cf ratR n → Q) (ε ε2 : Q), (∀ x, ratO.le ratR.zero (G x)) → (∀ x, ratO.le (G x) F) → ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → Cd η t τ ε ε2 n G →
        Na (wn w1 n) (ln l1 n) (wB (fun _ => b) n) (lB (t3 (a * 8)) n) (fB (gu η h) n) (MeasLoss.sp (ratR.mul (ratR.mul τ τ) κ) n)
          (En (ratR.mul (ratR.mul τ τ) κ) e8 (ratR.add (ratR.mul (ratR.mul e8 κ) (ratR.add ε ε2)) ζ1) n) G := by
  obtain ⟨E0, a, h, H⟩ := one_ex η δ μ l C1 κ p q e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 t F ζ1 t0 ht F0 z1
  refine ⟨E0, a, h, fun E w1 l1 hE w0 I1 hq τ t1 => ?_⟩
  obtain ⟨b, b0, b8, hb⟩ := H E w1 l1 hE w0 I1 hq τ t1
  refine ⟨b, b0, fun n G ε ε2 G0 GF ε0 ε20 hG => ?_⟩
  have T := to_sub ratR ratO _ _ t1
  have tn := ratO.le_trans _ _ _ LimLe.one_pos.1 t1
  have kn := ratO.le_trans _ _ _ LimLe.one_pos.1 κ1
  have s1 : ratO.le ratR.one (ratR.mul (ratR.mul τ τ) κ) :=
    of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ tn tn) (to_sub ratR ratO _ _ κ1)) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ tn T) T)) (by lib_ring)
  exact na_n w1 l1 (fun _ => b) (t3 (a * 8)) (gu η h) w0 I1 (fun _ => b0) e8 b8 _ _ s1
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e80 kn) (nn_add ratR ratO _ _ ε0 ε20)) z1.1) n G
    (pn w1 l1 _ _ _ η t τ ε ε2 F _ _ (fun f f0 fF hs o => hb f ε ε2 f0 fF hs ε0 ε20 o) n G G0 GF hG)
end

/-! ## the error -/

theorem en_li (σ K e : Q) : ∀ n, En σ K e n = ratR.mul e (En σ K ratR.one n)
  | 0 => by
    show ratR.zero = ratR.mul e ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add e (ratR.mul σ (ratR.mul K (En σ K e n))) = ratR.mul e (ratR.add ratR.one (ratR.mul σ (ratR.mul K (En σ K ratR.one n))))
    rw [en_li σ K e n]
    lib_ring

/-- **the error is as small as we like** -/
theorem en_sm (σ K r : Q) (s0 : ratO.le ratR.zero σ) (K0 : ratO.le ratR.zero K) (r0 : Pos ratR ratO r) (n : Nat) :
    ∃ e1, Pos ratR ratO e1 ∧ ∀ e, ratO.le e (ratR.add e1 e1) → ratO.le (En σ K e n) r := by
  have g0 : ∀ n, ratO.le ratR.zero (En σ K ratR.one n) := fun n => by
    induction n with
    | zero => exact ratO.le_refl _
    | succ n ih => exact nn_add ratR ratO _ _ LimLe.one_pos.1 (ratO.mul_nonneg _ _ s0 (ratO.mul_nonneg _ _ K0 ih))
  have g := g0 n
  have D : Pos ratR ratO (ratR.add ratR.one (ratR.add (En σ K ratR.one n) (En σ K ratR.one n))) :=
    BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ g g) (by lib_ring))
  have i0 := SphPos.inv_pos _ D
  have i1 : ratR.mul (ratR.add ratR.one (ratR.add (En σ K ratR.one n) (En σ K ratR.one n))) (invQ (ratR.add ratR.one (ratR.add (En σ K ratR.one n) (En σ K ratR.one n)))) = ratR.one := LibRat.mul_invQ _ D.2
  refine ⟨ratR.mul r (invQ (ratR.add ratR.one (ratR.add (En σ K ratR.one n) (En σ K ratR.one n)))), B2Box.pos_mul ratR ratO _ _ r0 i0, fun e he => ?_⟩
  rw [en_li]
  have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ he) g
  have b := ratO.mul_nonneg _ _ r0.1 i0.1
  generalize invQ (ratR.add ratR.one (ratR.add (En σ K ratR.one n) (En σ K ratR.one n))) = i at i1 a b
  generalize En σ K ratR.one n = u at i1 a ⊢
  have e2 : r = ratR.mul r (ratR.mul (ratR.add ratR.one (ratR.add u u)) i) := by
    rw [i1]
    lib_ring
  have e3 : ratO.le (ratR.mul e u) (ratR.mul r (ratR.mul (ratR.add ratR.one (ratR.add u u)) i)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) (by lib_ring)
  rw [← e2] at e3
  exact e3

end GridAll
#print axioms GridAll.e80
#print axioms GridAll.ar
#print axioms GridAll.c1
#print axioms GridAll.et0
#print axioms GridAll.one_ex
#print axioms GridAll.pn
#print axioms GridAll.n_ex
#print axioms GridAll.en_li
#print axioms GridAll.en_sm
