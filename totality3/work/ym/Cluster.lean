/-
  ym/Cluster — T45, cycle 38 (Lad1, any dimension): injection bounds in both directions, and the closure of a
  connected set with a detached part.

    inj2           S = c S ∪ d S for all S, F ≥ 0:   Σ_S F(c S, d S) ≤ Σ_A Σ_D F(A, D)
    rev_inj        Φ ≥ 0, F(A, D) ≤ [A = c(A ∪ D) ∧ D = d(A ∪ D)] Φ(A ∪ D):   Σ_A Σ_D F(A, D) ≤ Σ_S Φ(S)
    cl_union       A σ-connected, D disjoint from A, no plaquette of D a seed or touching A:  clS σ (A ∪ D) = A
  With Factor's c S = cl S, d S = S \ cl S these give, for B ⊆ P, the two sides of the cluster comparison.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Ratio

namespace Cluster

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count GPerm MaskMono Tail Ratio

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Injection bound, general form.** -/
theorem inj2 (n : Nat) (c d : List Bool → List Bool) (F : List Bool → List Bool → R)
    (hc : ∀ S, S.length = n → (c S).length = n) (hd : ∀ S, S.length = n → (d S).length = n)
    (hu : ∀ S, S.length = n → S = orB (c S) (d S)) (hF : ∀ A D, O.le K.zero (F A D)) :
    O.le (sumK K (fun S => F (c S) (d S)) (bools n))
      (sumK K (fun A => sumK K (fun D => F A D) (bools n)) (bools n)) := by
  have hmem := ChangeVar2D.mem_bools_len n
  have e1 : sumK K (fun S => F (c S) (d S)) (bools n)
      = sumK K (fun S => sumK K (fun A => sumK K (fun D =>
          if A = c S then (if D = d S then F A D else K.zero) else K.zero) (bools n)) (bools n)) (bools n) := by
    refine sumK_ext_mem K _ _ (bools n) (fun S hS => ?_)
    have hS' := hmem S hS
    have i1 : ∀ A, sumK K (fun D => if A = c S then (if D = d S then F A D else K.zero) else K.zero) (bools n)
        = (if A = c S then F A (d S) else K.zero) := by
      intro A
      by_cases hA : A = c S
      · rw [ip hA]
        refine (sumK_ext K _ _ (fun D => ?_) _).trans (sel K (F A (d S)) n (d S) (hd S hS'))
        rw [ip hA]
        by_cases hD : D = d S
        · rw [ip hD, ip hD, hD]
        · rw [ineg hD, ineg hD]
      · rw [ineg hA]
        exact (sumK_ext K _ _ (fun D => ineg hA) _).trans (sum_zero K _)
    rw [sumK_ext K _ _ i1]
    refine (sel K (F (c S) (d S)) n (c S) (hc S hS')).symm.trans (sumK_ext K _ _ (fun A => ?_) _)
    by_cases hA : A = c S
    · rw [ip hA, ip hA, hA]
    · rw [ineg hA, ineg hA]
  rw [e1, sumK_swap]
  refine MaskSum.sumK_le K O _ _ (bools n) (fun A hA => ?_)
  rw [sumK_swap]
  refine MaskSum.sumK_le K O _ _ (bools n) (fun D hD => ?_)
  have hAD := len_orB n A D (hmem A hA) (hmem D hD)
  refine O.le_trans _ _ _ (MaskSum.sumK_le K O _ (fun S => if S = orB A D then F A D else K.zero) (bools n)
    (fun S hS => ?_)) (by rw [sel K (F A D) n (orB A D) hAD]; exact O.le_refl _)
  by_cases h1 : A = c S
  · by_cases h2 : D = d S
    · rw [ip h1, ip h2, ip (by rw [h1, h2]; exact hu S (hmem S hS))]
      exact O.le_refl _
    · rw [ip h1, ineg h2]
      by_cases h3 : S = orB A D
      · rw [ip h3]; exact hF A D
      · rw [ineg h3]; exact O.le_refl _
  · rw [ineg h1]
    by_cases h3 : S = orB A D
    · rw [ip h3]; exact hF A D
    · rw [ineg h3]; exact O.le_refl _

/-- **Reverse injection bound.** -/
theorem rev_inj (n : Nat) (c d : List Bool → List Bool) (F : List Bool → List Bool → R) (Φ : List Bool → R)
    (hc : ∀ S, S.length = n → (c S).length = n) (hd : ∀ S, S.length = n → (d S).length = n)
    (hΦ : ∀ S, O.le K.zero (Φ S))
    (hF : ∀ A D, A.length = n → D.length = n →
      O.le (F A D) (if A = c (orB A D) ∧ D = d (orB A D) then Φ (orB A D) else K.zero)) :
    O.le (sumK K (fun A => sumK K (fun D => F A D) (bools n)) (bools n)) (sumK K Φ (bools n)) := by
  have hmem := ChangeVar2D.mem_bools_len n
  -- step 1: bound F by the selection form
  have s1 : O.le (sumK K (fun A => sumK K (fun D => F A D) (bools n)) (bools n))
      (sumK K (fun A => sumK K (fun D => sumK K (fun S =>
        if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero) (bools n)) (bools n)) (bools n)) := by
    refine MaskSum.sumK_le K O _ _ (bools n) (fun A hA => MaskSum.sumK_le K O _ _ (bools n) (fun D hD => ?_))
    refine O.le_trans _ _ _ (hF A D (hmem A hA) (hmem D hD)) (O.le_trans _ _ _ ?_
      (O.le_refl (sumK K (fun S => if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero) (bools n))))
    have hAD := len_orB n A D (hmem A hA) (hmem D hD)
    by_cases cnd : A = c (orB A D) ∧ D = d (orB A D)
    · rw [ip cnd, ← sel K (Φ (orB A D)) n (orB A D) hAD]
      refine MaskSum.sumK_le K O _ _ (bools n) (fun S _ => ?_)
      by_cases e : S = orB A D
      · rw [ip e, ip ⟨e, by rw [e]; exact cnd.1, by rw [e]; exact cnd.2⟩, e]; exact O.le_refl _
      · rw [ineg e, ineg (fun h => e h.1)]; exact O.le_refl _
    · rw [ineg cnd]
      have := MaskSum.sumK_le K O (fun _ => K.zero)
        (fun S => if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero) (bools n) (fun S _ => by
          by_cases e : S = orB A D ∧ A = c S ∧ D = d S
          · rw [ip e]; exact hΦ S
          · rw [ineg e]; exact O.le_refl _)
      rw [sum_zero] at this
      exact this
  refine O.le_trans _ _ _ s1 ?_
  rw [sumK_ext K _ _ (fun A => sumK_swap K _ (bools n) (bools n)), sumK_swap]
  refine MaskSum.sumK_le K O _ _ (bools n) (fun S hS => ?_)
  have hS' := hmem S hS
  -- Σ_A Σ_D [S = A ∪ D ∧ A = c S ∧ D = d S] Φ S ≤ Σ_A Σ_D [A = c S][D = d S] Φ S = Φ S
  have t1 : O.le (sumK K (fun A => sumK K (fun D => if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero) (bools n)) (bools n))
      (sumK K (fun A => if A = c S then sumK K (fun D => if D = d S then Φ S else K.zero) (bools n) else K.zero) (bools n)) := by
    refine MaskSum.sumK_le K O _ _ (bools n) (fun A _ => ?_)
    by_cases hA : A = c S
    · rw [ip hA]
      refine MaskSum.sumK_le K O _ _ (bools n) (fun D _ => ?_)
      by_cases hD : D = d S
      · rw [ip hD]
        by_cases e : S = orB A D ∧ A = c S ∧ D = d S
        · rw [ip e]; exact O.le_refl _
        · rw [ineg e]; exact hΦ S
      · rw [ineg hD, ineg (fun h => hD h.2.2)]; exact O.le_refl _
    · rw [ineg hA]
      have := MaskSum.sumK_le K O _ (fun _ => K.zero) (bools n) (fun D _ => by
        show O.le (if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero) K.zero
        rw [ineg (fun h => hA h.2.1)]; exact O.le_refl _)
      rw [sum_zero] at this
      exact this
  refine O.le_trans _ _ _ t1 ?_
  have e2 : ∀ A, (if A = c S then sumK K (fun D => if D = d S then Φ S else K.zero) (bools n) else K.zero)
      = (if A = c S then Φ S else K.zero) := fun A => by
    by_cases hA : A = c S
    · rw [ip hA, ip hA]; exact sel K (Φ S) n (d S) (hd S hS')
    · rw [ineg hA, ineg hA]
  rw [sumK_ext K _ _ e2, sel K (Φ S) n (c S) (hc S hS')]
  exact O.le_refl _

theorem nth_orB : ∀ (x y : List Bool) (i : Nat), x.length = y.length → nthB (orB x y) i = (nthB x i || nthB y i)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => absurd h Nat.noConfusion
  | _ :: _, [], _, h => absurd h Nat.noConfusion
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: x, _ :: y, i + 1, h => nth_orB x y i (Nat.succ.inj h)

theorem nth_notB : ∀ (x : List Bool) (i : Nat), i < x.length → nthB (notB x) i = !(nthB x i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: x, i + 1, h => nth_notB x i (Nat.lt_of_succ_lt_succ h)

theorem nth_disj : ∀ (A D : List Bool) (i : Nat), disjM A D → nthB A i = true → nthB D i = false
  | [], _, _, _, h => absurd h Bool.noConfusion
  | _ :: _, [], _, _, _ => rfl
  | a :: _, d :: _, 0, h, ha => by
    cases d
    · rfl
    · exact absurd ⟨ha, rfl⟩ h.1
  | _ :: A, _ :: D, i + 1, h, ha => nth_disj A D i h.2 ha

/-- **A detached part does not change the connected part.** -/
theorem cl_union (σ : List Nat → Bool) (P : List (List Nat)) (A D : List Bool)
    (hA : A.length = P.length) (hD : D.length = P.length) (hconn : clS σ P A = A) (hdisj : disjM A D)
    (hDs : ∀ i, i < P.length → nthB D i = true → σ (nthL P i) = false ∧ anyT P A (nthL P i) = false) :
    clS σ P (orB A D) = A := by
  have hAD : (orB A D).length = P.length := len_orB _ A D hA hD
  have key : ∀ k, iter (Vs σ P) P.length (orB A D) k = iter (Vs σ P) P.length A k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hXA : leB (iter (Vs σ P) P.length A k) A := iter_le_S (Vs σ P) P.length (hV σ P) A hA k
      have l1 := iter_len (Vs σ P) P.length (hV σ P) (orB A D) hAD (k + 1)
      have l2 := iter_len (Vs σ P) P.length (hV σ P) A hA (k + 1)
      refine ext_nth _ _ (l1.trans l2.symm) (fun i => ?_)
      by_cases hi : i < P.length
      · rw [iter_nth σ P (orB A D) hAD k i hi, iter_nth σ P A hA k i hi, ih, nth_orB A D i (hA.trans hD.symm)]
        cases eA : nthB A i with
        | true => rfl
        | false =>
          cases eD : nthB D i with
          | false => rfl
          | true =>
            show (true && _) = (false && _)
            have hs := hDs i hi eD
            have hx : nthB (iter (Vs σ P) P.length A k) i = false := by
              cases e : nthB (iter (Vs σ P) P.length A k) i
              · rfl
              · rw [of_leB _ _ hXA i e] at eA; exact absurd eA Bool.noConfusion
            have hany : anyT P (iter (Vs σ P) P.length A k) (nthL P i) = false := by
              cases e : anyT P (iter (Vs σ P) P.length A k) (nthL P i)
              · rfl
              · obtain ⟨j, hj, hj1, hj2⟩ := anyT_ex P _ _ e
                have := anyT_of P A (nthL P i) j (of_leB _ _ hXA j hj1) hj2 hj
                rw [hs.2] at this; exact absurd this Bool.noConfusion
            rw [hx, hs.1, hany]; rfl
      · have ge : P.length ≤ i := Nat.le_of_not_lt hi
        rw [nthB_ge _ i (by rw [l1]; exact ge), nthB_ge _ i (by rw [l2]; exact ge)]
  show iter (Vs σ P) P.length (orB A D) P.length = A
  rw [key]
  exact hconn

theorem rest_eq (A D : List Bool) (hl : A.length = D.length) (hdisj : disjM A D) :
    andB (orB A D) (notB A) = D := by
  have hAD : (orB A D).length = A.length := len_orB _ A D rfl hl.symm
  refine ext_nth _ _ ((len_andB _ _ (hAD.trans (len_notB A).symm)).trans (hAD.trans hl)) (fun i => ?_)
  by_cases hi : i < A.length
  · rw [nth_andB, nth_orB A D i hl, nth_notB A i hi]
    cases eA : nthB A i
    · cases nthB D i <;> rfl
    · rw [nth_disj A D i hdisj eA]; rfl
  · have ge : A.length ≤ i := Nat.le_of_not_lt hi
    rw [nthB_ge _ i (by rw [len_andB _ _ (hAD.trans (len_notB A).symm), hAD]; exact ge), nthB_ge D i (by rw [← hl]; exact ge)]

end Cluster

#print axioms Cluster.inj2
#print axioms Cluster.rev_inj
#print axioms Cluster.cl_union
#print axioms Cluster.rest_eq
