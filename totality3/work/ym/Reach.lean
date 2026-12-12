/-
  ym/Reach — T45, cycle 40 (Lad1, ℤ₂, any dimension): connected sets that leave a ball are large; the tail bound.

  σ q = touch q n (seeds = plaquettes touching the loop). ball R = R closure steps from the seeds in the full list:
    ball R = iter (Vs σ P) N (all plaquettes) R.
    iter_mono       S ⊆ S'  ⇒  iter_S k ⊆ iter_S' k
    stable          iter (k+1) = iter k  ⇒  iter (k + j) = iter k
    reach           A connected, A ⊄ ball R  ⇒  |A| ≥ R
    T_tail          if ball R ⊆ B then, for t = u x and x (1+y)^Dg ≤ y,
                      T(B) ≤ u^R (1 + y)^s       (s = number of seeds)
  With Approx.approx: ⟨W⟩_P ≤ ⟨W⟩_B + u^R (1+y)^s for B ⊇ ball R, uniformly in P.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Approx
import ym.AreaUpper

namespace Reach

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count GPerm MaskMono Tail Ratio Cluster Approx AreaUpper

variable {R : Type} (K : DetChain.CRing R)

theorem anyT_mono (P : List (List Nat)) (X X' : List Bool) (h : leB X X') (q : List Nat) :
    anyT P X q = true → anyT P X' q = true := fun e => by
  obtain ⟨j, hj, h1, h2⟩ := anyT_ex P X q e
  exact anyT_of P X' q j (of_leB X X' h j h1) h2 hj

theorem V_mono (σ : List Nat → Bool) (P : List (List Nat)) (X X' : List Bool) (hX : X.length = P.length)
    (h : leB X X') : leB (Vs σ P X) (Vs σ P X') := by
  have hX' : X'.length = P.length := (leB_len X X' h).symm.trans hX
  refine leB_of _ _ ((leB_len _ _ (Vs_ge σ P X hX)).symm.trans ((leB_len X X' h).trans (leB_len _ _ (Vs_ge σ P X' hX'))))
    (fun i hi => ?_)
  by_cases hiP : i < P.length
  · rw [Vs, nth_vAux _ P X i hX hiP] at hi
    rw [Vs, nth_vAux _ P X' i hX' hiP]
    cases e1 : nthB X i
    · rw [e1, Bool.false_or] at hi
      cases e2 : σ (nthL P i)
      · rw [e2, Bool.false_or] at hi
        rw [anyT_mono P X X' h _ hi, Bool.or_true, Bool.or_true]
      · rw [Bool.true_or, Bool.or_true]
    · rw [of_leB X X' h i e1]; rfl
  · rw [nthB_ge _ i (by rw [← leB_len _ _ (Vs_ge σ P X hX), hX]; exact Nat.le_of_not_lt hiP)] at hi
    exact absurd hi Bool.noConfusion

theorem andB_mono2 (S S' X X' : List Bool) (h1 : leB S S') (h2 : leB X X') (hl : S.length = X.length) :
    leB (andB S X) (andB S' X') :=
  leB_of _ _ ((len_andB S X hl).trans ((leB_len S S' h1).trans
      (len_andB S' X' ((leB_len S S' h1).symm.trans (hl.trans (leB_len X X' h2)))).symm))
    (fun i hi => by
      rw [nth_andB] at hi ⊢
      cases e1 : nthB S i <;> cases e2 : nthB X i <;> rw [e1, e2] at hi
      · exact absurd hi Bool.noConfusion
      · exact absurd hi Bool.noConfusion
      · exact absurd hi Bool.noConfusion
      · rw [of_leB S S' h1 i e1, of_leB X X' h2 i e2]; rfl)

theorem iter_mono (σ : List Nat → Bool) (P : List (List Nat)) (S S' : List Bool) (hS : S.length = P.length)
    (hS' : S'.length = P.length) (h : leB S S') :
    ∀ k, leB (iter (Vs σ P) P.length S k) (iter (Vs σ P) P.length S' k)
  | 0 => leB_refl _
  | k + 1 => by
    have ih := iter_mono σ P S S' hS hS' h k
    have hl := iter_len (Vs σ P) P.length (hV σ P) S hS k
    exact andB_mono2 S S' _ _ h (V_mono σ P _ _ hl ih) (hS.trans (hl.symm.trans (leB_len _ _ (Vs_ge σ P _ hl))))

theorem stable (σ : List Nat → Bool) (P : List (List Nat)) (A : List Bool) (k : Nat)
    (h : iter (Vs σ P) P.length A (k + 1) = iter (Vs σ P) P.length A k) :
    ∀ j, iter (Vs σ P) P.length A (k + j) = iter (Vs σ P) P.length A k
  | 0 => rfl
  | j + 1 => by
    show andB A (Vs σ P (iter (Vs σ P) P.length A (k + j))) = _
    rw [stable σ P A k h j]
    exact h

theorem exists_out : ∀ A B : List Bool, A.length = B.length → ¬ andB A B = A →
    ∃ i, nthB A i = true ∧ nthB B i = false
  | [], _, _, h => absurd rfl h
  | _ :: _, [], hl, _ => absurd hl Nat.noConfusion
  | a :: A, b :: B, hl, h => by
    cases a <;> cases b
    · obtain ⟨i, h1, h2⟩ := exists_out A B (Nat.succ.inj hl) (fun e => h (by
        show (false && false) :: andB A B = false :: A; rw [e]; rfl))
      exact ⟨i + 1, h1, h2⟩
    · obtain ⟨i, h1, h2⟩ := exists_out A B (Nat.succ.inj hl) (fun e => h (by
        show (false && true) :: andB A B = false :: A; rw [e]; rfl))
      exact ⟨i + 1, h1, h2⟩
    · exact ⟨0, rfl, rfl⟩
    · obtain ⟨i, h1, h2⟩ := exists_out A B (Nat.succ.inj hl) (fun e => h (by
        show (true && true) :: andB A B = true :: A; rw [e]; rfl))
      exact ⟨i + 1, h1, h2⟩

theorem nth_tr : ∀ L j, j < L → nthB (tr L) j = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | L + 1, j + 1, h => nth_tr L j (Nat.lt_of_succ_lt_succ h)

def ball (σ : List Nat → Bool) (P : List (List Nat)) (Rr : Nat) : List Bool :=
  iter (Vs σ P) P.length (tr P.length) Rr

/-- **Connected sets that leave the ball are large.** -/
theorem reach (σ : List Nat → Bool) (P : List (List Nat)) (A : List Bool) (hA : A.length = P.length)
    (hconn : clS σ P A = A) (Rr : Nat) (i : Nat) (hAi : nthB A i = true) (hbi : nthB (ball σ P Rr) i = false) :
    Rr ≤ cnt A := by
  have htr : (tr P.length).length = P.length := len_tr _
  have hAtr : leB A (tr P.length) := leB_of _ _ (hA.trans htr.symm) (fun j hj => by
    by_cases hjP : j < P.length
    · exact nth_tr P.length j hjP
    · rw [nthB_ge A j (by rw [hA]; exact Nat.le_of_not_lt hjP)] at hj; exact absurd hj Bool.noConfusion)
  -- the R-th iterate of A misses i
  have hmiss : nthB (iter (Vs σ P) P.length A Rr) i = false := by
    cases e : nthB (iter (Vs σ P) P.length A Rr) i
    · rfl
    · have := of_leB _ _ (iter_mono σ P A (tr P.length) hA htr hAtr Rr) i e
      rw [show nthB (iter (Vs σ P) P.length (tr P.length) Rr) i = nthB (ball σ P Rr) i from rfl, hbi] at this
      exact absurd this Bool.noConfusion
  cases Rr with
  | zero => exact Nat.zero_le _
  | succ k =>
    cases iter_step (Vs σ P) P.length (hV σ P) A hA k with
    | inr h => exact Nat.le_trans h (leB_cnt _ _ (iter_le_S (Vs σ P) P.length (hV σ P) A hA (k + 1)))
    | inl h =>
      -- stable from k on, so the (k+1)-th iterate is cl A = A, which contains i
      have st := stable σ P A k h
      have e1 : iter (Vs σ P) P.length A (k + 1) = A := by
        cases split_nat k P.length with
        | inl hd =>
          obtain ⟨d, hd⟩ := hd
          have a := st 1
          have b := st d
          rw [hd] at b
          rw [a, ← b]
          exact hconn
        | inr hj =>
          obtain ⟨j, hj⟩ := hj
          rw [st 1, hj]
          rw [iter_late (Vs σ P) P.length (hV σ P) A hA j]
          exact hconn
      rw [e1, hAi] at hmiss
      exact absurd hmiss Bool.noConfusion

variable (O : ORing K)

/-- **Tail bound.** -/
theorem T_tail (h1 : O.le K.zero K.one) (u x y : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (n : List Nat) (P : List (List Nat)) (Dg Rr : Nat)
    (hdeg : ∀ v, v < P.length → cnt (P.map (fun q => touch q (nthL P v))) ≤ Dg)
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (B Pm : List Bool) (hball : leB (ball (fun q => touch q n) P Rr) B) :
    O.le (T K (K.mul u x) n P B Pm)
      (K.mul (pwR K u Rr) (pwR K (K.add K.one y) (cnt (P.map (fun q => touch q n))))) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  have d := D_bound K O h1 x y hx hy P Dg hdeg hxy N σ (tr N) (len_tr _) (by rw [cnt_tr]; exact Nat.le_refl _)
  have etr' : andB (tr N) (P.map σ) = P.map σ := by
    have := andB_tr' (P.map σ); rw [len_map] at this; exact this
  rw [etr'] at d
  have d' := O.mul_le_mul_right _ _ _ d (AreaLower.pw_nn K O u hu0 h1 Rr)
  rw [K.mul_comm (D K x σ P (tr N)), K.mul_comm (pwR K (K.add K.one y) _)] at d'
  refine O.le_trans _ _ _ ?_ d'
  show O.le (sumK K _ (bools N)) (K.mul (pwR K u Rr) (sumK K _ (bools N)))
  rw [mul_sumK]
  refine MaskSum.sumK_le K O _ _ (bools N) (fun A hA => ?_)
  have hAl := hmem A hA
  have etr : andB A (tr N) = A := by rw [← hAl]; exact andB_tr A
  by_cases c : clS σ P A = A ∧ andB A Pm = A ∧ ¬ andB A B = A
  · rw [ip c, ip ⟨etr, c.1⟩, term_eq K _ P n A hAl]
    have hBl : B.length = N := (leB_len _ _ hball).symm.trans (iter_len (Vs σ P) N (hV σ P) (tr N) (len_tr _) Rr)
    obtain ⟨i, hAi, hBi⟩ := exists_out A B (hAl.trans hBl.symm) c.2.2
    have hbi : nthB (ball σ P Rr) i = false := by
      cases e : nthB (ball σ P Rr) i
      · rfl
      · rw [of_leB _ _ hball i e] at hBi; exact absurd hBi Bool.noConfusion
    have hR := reach σ P A hAl c.1 Rr i hAi hbi
    cases hev : evenAll (zadd n (bdS P A))
    · exact O.mul_nonneg _ _ (AreaLower.pw_nn K O u hu0 h1 Rr) (AreaLower.pw_nn K O x hx h1 _)
    · exact pw_tail K O h1 u x hu0 hu1 hx Rr (cnt A) hR
  · rw [ineg c]
    exact O.mul_nonneg _ _ (AreaLower.pw_nn K O u hu0 h1 Rr) (by
      by_cases e : andB A (tr N) = A ∧ clS σ P A = A
      · rw [ip e]; exact AreaLower.pw_nn K O x hx h1 _
      · rw [ineg e]; exact O.le_refl _)

end Reach

#print axioms Reach.V_mono
#print axioms Reach.iter_mono
#print axioms Reach.reach
#print axioms Reach.T_tail
