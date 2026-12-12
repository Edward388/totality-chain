/-
  T194 (classifying topos), part 33. found/Gt33 — semantic compatibility
  of the arrows m_n from their agreement on the pullbacks B_n ×_A B_k
  (π' ; m_k ≡ π ; m_n).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt32

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {A X : SObj} (F : CFam T A) (mx : (n : Nat) → (SynCat T).Hom (F.B n) X)

/-- agreement of the arrows on the pullbacks -/
def PbAgree : Prop :=
  ∀ n k, ArrEq T X (compF (F.B k).n X.n (projF (pbObj T (F.u n).2 (F.u k).2) (F.B k).n 0) (mx k).1)
    (compF (F.B n).n X.n (projF (pbObj T (F.u n).2 (F.u k).2) (F.B n).n (F.B k).n) (mx n).1)

theorem cmp_of (h : PbAgree T F mx) : CmpG T F mx := by
  intro n k N c ρ xs xs' zs zs' hxl hxl' hzl hzl' fn fk mn mk i hi
  let P := pbObj T (F.u n).2 (F.u k).2
  let ρP := extLV N.M (extLV N.M ρ xs) xs'
  have shP : ∀ j, ρP (j + (F.B k).n) = extLV N.M ρ xs j := shift_val N.M _ xs' (F.B k).n hxl'
  have hP : force N.K N.M c ρP P.φ := by
    refine exN_of N.K N.M _ A.n ρP (witL N.M ρ A.n) (len_witL N.M ρ A.n)
      ((pb_body T N (θ := (F.u n).1) (f := (F.u k).1) ρP _ (len_witL N.M ρ A.n)).2 ⟨?_, ?_⟩)
    · exact force_eqval N.K N.M (fun m => extLV_base N.M (fun j => (shP j).symm) _ m) _ fn
    · exact force_agree N.K N.M _ (A.n + (F.B k).n) (F.u k).2.1
        (agree_blocks N.M _ _ _ _ A.n (F.B k).n (len_witL N.M ρ A.n) (len_witL N.M ρ A.n)
          (fun j hj => by
            rw [extLV_lt N.M (extLV N.M ρ xs') ρP _ j (by rw [len_witL]; exact hj)]
            exact (N.M.P.obj c).refl _)
          (fun j hj => by
            rw [extLV_lt N.M ρ (extLV N.M ρ xs) xs' j (by rw [hxl']; exact hj)]
            exact (N.M.P.obj c).refl _)) fk
  have mk' : force N.K N.M c (extLV N.M ρP zs') (mx k).1 :=
    force_agree N.K N.M _ (X.n + (F.B k).n) (mx k).2.1
      (agree_blocks N.M _ _ _ _ X.n (F.B k).n hzl' hzl'
        (fun j hj => by
          rw [extLV_lt N.M (extLV N.M ρ xs') ρP zs' j (by rw [hzl']; exact hj)]
          exact (N.M.P.obj c).refl _)
        (fun j hj => by
          rw [extLV_lt N.M ρ (extLV N.M ρ xs) xs' j (by rw [hxl']; exact hj)]
          exact (N.M.P.obj c).refl _)) mk
  have ck := (comp_proj T P (F.B k) X 0 (by show 0 + (F.B k).n ≤ (F.B k).n + (F.B n).n; rw [Nat.zero_add]; exact Nat.le_add_right _ _)
    (pb_A' T (F.u k).2) (mx k).2 N c ρP zs' hzl').2 ⟨hP, mk'⟩
  have cn := (h n k N c ρP zs' hzl').1 ck
  have mn' := ((comp_proj T P (F.B n) X (F.B k).n (Nat.le_refl _) (pb_B T (F.u n).2) (mx n).2 N c ρP zs' hzl').1 cn).2
  have mn'' : force N.K N.M c (extLV N.M (extLV N.M ρ xs) zs') (mx n).1 :=
    force_eqval N.K N.M (fun m => extLV_base N.M shP zs' m) _ mn'
  have q := (mx n).2.2.2.2 N c (extLV N.M ρ xs) zs zs' hzl hzl' mn mn'' i hi
  rw [extLV_lt N.M (extLV N.M ρ xs) ρ zs i (by rw [hzl]; exact hi),
    extLV_lt N.M (extLV N.M ρ xs) ρ zs' i (by rw [hzl']; exact hi)] at q
  exact q

end Gt

end Found

#print axioms Found.Gt.cmp_of
