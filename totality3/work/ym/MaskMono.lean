/-
  ym/MaskMono — T45, cycle 36 (Lad1, ℤ₂, any dimension): ⟨W⟩ is nondecreasing along nested plaquette masks.

    diff_exists     M ⊆ M', M ≠ M'  ⇒  some v is in M' and not in M
    G0_ge_one       G_0(M) ≥ 1
    mask_mono       M ⊆ M'  ⇒  G_W(M) G_0(M') ≤ G_W(M') G_0(M),   i.e.  ⟨W⟩_M ≤ ⟨W⟩_M'
  (G(M) = G n (selL P M); free boundary conditions; chain of GPerm.gksG_mask, cancelling G_0 ≥ 1.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GPerm

namespace MaskMono

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count GPerm

variable {R : Type} (K : DetChain.CRing R)

theorem diff_exists : ∀ x y : List Bool, leB x y → x ≠ y →
    ∃ v, v < x.length ∧ nthB x v = false ∧ nthB y v = true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | a :: x, b :: y, h, hne => by
    cases a <;> cases b
    · obtain ⟨v, hv, h1, h2⟩ := diff_exists x y h.2 (fun e' => hne (by rw [e']))
      exact ⟨v + 1, Nat.succ_lt_succ hv, h1, h2⟩
    · exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
    · exact absurd (h.1 rfl) Bool.noConfusion
    · obtain ⟨v, hv, h1, h2⟩ := diff_exists x y h.2 (fun e' => hne (by rw [e']))
      exact ⟨v + 1, Nat.succ_lt_succ hv, h1, h2⟩

theorem leB_upd (M M' : List Bool) (v : Nat) (hv : v < M.length) (hl : M.length = M'.length)
    (h : leB M M') (hM' : nthB M' v = true) : leB (upd M v true) M' :=
  leB_of _ _ ((len_upd M v true).trans hl) (fun i hi => by
    rw [nth_upd M v true i hv] at hi
    by_cases e : i = v
    · rw [e]; exact hM'
    · rw [ineg e] at hi; exact of_leB M M' h i hi)

variable (O : ORing K)

theorem G0_ge_one (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (L : Nat) (Q : List (List Nat)) :
    O.le K.one (G K t (zl L) Q) := by
  have := G_ge_nil K O h1 t ht Q (zl L)
  have e1 : G K t (zl L) [] = K.one := by
    show (if evenAll (zl L) = true then K.one else K.zero) = K.one
    rw [even_zl]; rfl
  rw [e1] at this
  exact this

/-- **Volume monotonicity along masks.** -/
theorem mask_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (n : List Nat) (hn : n.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L)
    (M' : List Bool) (hM' : M'.length = P.length) :
    ∀ (f : Nat) (M : List Bool), M.length = P.length → leB M M' → cnt M' ≤ cnt M + f →
      O.le (K.mul (G K t n (selL P M)) (G K t (zl L) (selL P M'))) (K.mul (G K t n (selL P M')) (G K t (zl L) (selL P M))) := by
  intro f
  induction f with
  | zero =>
    intro M hM hle hc
    have e : M = M' := by
      by_cases e : M = M'
      · exact e
      · have := leB_cnt_lt M M' hle e
        exact absurd (Nat.lt_of_lt_of_le this hc) (Nat.lt_irrefl _)
    rw [e]; exact O.le_refl _
  | succ f ih =>
    intro M hM hle hc
    by_cases e : M = M'
    · rw [e]; exact O.le_refl _
    · obtain ⟨v, hv, hMv, hM'v⟩ := diff_exists M M' hle e
      let M1 := upd M v true
      have hM1 : M1.length = P.length := (len_upd M v true).trans hM
      have hle1 : leB M1 M' := leB_upd M M' v hv (hM.trans hM'.symm) hle hM'v
      have hc1 : cnt M' ≤ cnt M1 + f := by
        show cnt M' ≤ cnt (upd M v true) + f
        rw [cnt_upd_true M v hv hMv, Nat.add_right_comm]
        exact Nat.le_trans hc (Nat.le_of_eq (Nat.add_succ _ _))
      have a := gksG_mask K O h1 h10 t ht0 ht1 L n hn P hP M hM v (by rw [← hM]; exact hv) hMv
      have b := ih M1 hM1 hle1 hc1
      -- names
      let gW := G K t n (selL P M)
      let gW1 := G K t n (selL P M1)
      let gW' := G K t n (selL P M')
      let z := G K t (zl L) (selL P M)
      let z1 := G K t (zl L) (selL P M1)
      let z' := G K t (zl L) (selL P M')
      have z1p : O.le K.one z1 := G0_ge_one K O h1 t ht0 L _
      have z1n : O.le K.zero z1 := O.le_trans _ _ _ h1 z1p
      have z1ne : z1 ≠ K.zero := fun hz => by rw [hz] at z1p; exact h10 (O.le_antisymm _ _ z1p h1)
      have zp : O.le K.zero z := O.le_trans _ _ _ h1 (G0_ge_one K O h1 t ht0 L _)
      have z'p : O.le K.zero z' := O.le_trans _ _ _ h1 (G0_ge_one K O h1 t ht0 L _)
      -- gW z1 ≤ gW1 z ;  gW1 z' ≤ gW' z1
      have a' := O.mul_le_mul_right _ _ _ a z'p
      have b' := O.mul_le_mul_right _ _ _ b zp
      -- (gW z1) z' ≤ (gW1 z) z' = (gW1 z') z ≤ (gW' z1) z
      have e1 : K.mul (K.mul gW1 z) z' = K.mul (K.mul gW1 z') z := by
        rw [K.mul_assoc, K.mul_comm z z', ← K.mul_assoc]
      have c := O.le_trans _ _ _ (e1 ▸ a') b'
      have e2 : K.mul (K.mul gW z1) z' = K.mul (K.mul gW z') z1 := by
        rw [K.mul_assoc, K.mul_comm z1 z', ← K.mul_assoc]
      have e3 : K.mul (K.mul gW' z1) z = K.mul (K.mul gW' z) z1 := by
        rw [K.mul_assoc, K.mul_comm z1 z, ← K.mul_assoc]
      rw [e2, e3] at c
      exact O.pos_cancel _ _ _ z1n z1ne c

end MaskMono

#print axioms MaskMono.diff_exists
#print axioms MaskMono.leB_upd
#print axioms MaskMono.G0_ge_one
#print axioms MaskMono.mask_mono
