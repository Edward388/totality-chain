/-
  lib/acc/AccExU.lean — T46 shared library, P vs NP cell 5' (round 590, Yu ladder Y4h). Eliminating the normalizing
  coordinate x from a normalized basis u0 :: Us (u0 x = 1, Us vanish at x): E_x U = zeroAt u0 x :: Us. A combination
  of E_x U is the x-cleared combination of U (lcF_EU). If a i >= 2 at i = 1 (ms_1(U) >= 2), E_x U is independent
  (exu_indep). Lifting lists from span(E_x U) to span(U) changes supports by at most one coordinate (suppL_rel), so
  ms_i(E_x U) >= ms_i(U) - 1 (exu_ms).
    beq_ne', zeroAt_add, lcF_EU, scnt_zero, scnt_le1, indep_single, exu_indep, Rel, lift_list, lcF_rel, anyNZ_rel,
    suppL_eq, suppL_rel, exu_ms
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNormB
namespace LibAccExU
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld scnt zeroAt)
open LibAccVecSp (lcF InSp inSp_lcF lcF_inSp)
open LibAccEch2 (Indep lcF_vanish)
open LibAccMS (anyNZ suppL MS suppL_one dz_of_zero)

variable {R : Type} {K : CRing R}

theorem beq_ne' (j x : Nat) (h : j ≠ x) : Nat.beq j x = false := by
  cases e : Nat.beq j x
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem lcF_EU (x : Nat) (u0 : Nat → R) (Us : List (Nat → R)) (hUs : ∀ v, v ∈ Us → v x = K.zero) (c : Nat → R) (j : Nat) :
    lcF K (zeroAt K u0 x :: Us) c j = zeroAt K (lcF K (u0 :: Us) c) x j := by
  show K.add (K.mul (c 0) (cond (Nat.beq j x) K.zero (u0 j))) (lcF K Us (fun i => c (i + 1)) j)
    = cond (Nat.beq j x) K.zero (K.add (K.mul (c 0) (u0 j)) (lcF K Us (fun i => c (i + 1)) j))
  cases e : Nat.beq j x
  · rfl
  · have ex : j = x := Nat.eq_of_beq_eq_true e
    show K.add (K.mul (c 0) K.zero) (lcF K Us (fun i => c (i + 1)) j) = K.zero
    rw [ex, lcF_vanish K x Us _ hUs]; lib_ring

theorem scnt_zero (F : Fld K) (v : Nat → R) : ∀ M, (∀ j, j < M → v j = K.zero) → scnt F.dz v M = 0
  | 0, _ => rfl
  | M + 1, h => by
    show scnt F.dz v M + cond (F.dz (v M)) 0 1 = 0
    rw [scnt_zero F v M (fun j hj => h j (Nat.lt_succ_of_lt hj)), h M (Nat.lt_succ_self M), F.dz_zero]; rfl

theorem scnt_le1 (F : Fld K) (v : Nat → R) (x : Nat) : ∀ M, (∀ j, j < M → j ≠ x → v j = K.zero) → scnt F.dz v M ≤ 1
  | 0, _ => Nat.zero_le 1
  | M + 1, h => by
    show scnt F.dz v M + cond (F.dz (v M)) 0 1 ≤ 1
    cases e : Nat.beq M x
    · have hM : M ≠ x := fun q => by rw [q, LibAccSqZero.beq_self'] at e; exact Bool.noConfusion e
      rw [h M (Nat.lt_succ_self M) hM, F.dz_zero]
      exact scnt_le1 F v x M (fun j hj hx => h j (Nat.lt_succ_of_lt hj) hx)
    · have ex : M = x := Nat.eq_of_beq_eq_true e
      rw [scnt_zero F v M (fun j hj => h j (Nat.lt_succ_of_lt hj) (fun q => by rw [q, ex] at hj; exact Nat.lt_irrefl x hj))]
      cases F.dz (v M)
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1

theorem indep_single (F : Fld K) (N : Nat) (v : Nat → R) (j : Nat) (hj : j < N) (hv : F.dz (v j) = false) : Indep K N [v] := by
  intro c hc i hi
  have q := hc j hj
  have q' : K.mul (c 0) (v j) = K.zero := by
    have r : lcF K [v] c j = K.add (K.mul (c 0) (v j)) K.zero := rfl
    rw [r] at q; rw [← q]; lib_ring
  match i, hi with
  | 0, _ =>
    have e : c 0 = K.mul (K.mul (c 0) (v j)) (F.inv (v j)) := by
      have r : K.mul (K.mul (c 0) (v j)) (F.inv (v j)) = K.mul (c 0) (K.mul (F.inv (v j)) (v j)) := by lib_ring
      rw [r, F.hinv _ hv]; lib_ring
    rw [e, q']; lib_ring
  | i + 1, hi => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)

/-- **E_x U is independent when ms_1(U) >= 2.** -/
theorem exu_indep (F : Fld K) (N x : Nat) (hx : x < N) (a : Nat → Nat) (ha : 2 ≤ a 1) (u0 : Nat → R) (Us : List (Nat → R))
    (hUs : ∀ v, v ∈ Us → v x = K.zero) (hi : Indep K N (u0 :: Us)) (hm : MS F N a (u0 :: Us)) :
    Indep K N (zeroAt K u0 x :: Us) := by
  intro c hc
  let v := lcF K (u0 :: Us) c
  have hv : ∀ j, j < N → j ≠ x → v j = K.zero := fun j hj hjx => by
    have q := hc j hj
    rw [lcF_EU x u0 Us hUs c j] at q
    show lcF K (u0 :: Us) c j = K.zero
    rw [← q]; show _ = cond (Nat.beq j x) K.zero _; rw [beq_ne' j x hjx]; rfl
  cases e : F.dz (v x)
  · exfalso
    have h1 := hm [v] (indep_single F N v x hx e) (fun w hw => by
      cases hw with
      | head => exact lcF_inSp K N _ c
      | tail _ h => exact nomatch h) (Nat.le_refl 1)
    rw [suppL_one] at h1
    have h2 := scnt_le1 F v x N hv
    exact absurd (Nat.le_trans ha (Nat.le_trans h1 h2)) (by decide)
  · have hz := F.hz _ e
    exact hi c (fun j hj => by
      cases ej : Nat.beq j x
      · exact hv j hj (fun q => by rw [q, LibAccSqZero.beq_self'] at ej; exact Bool.noConfusion ej)
      · rw [Nat.eq_of_beq_eq_true ej]; exact hz)

/-- Pointwise relation: W is the x-cleared W'. -/
def Rel (K : CRing R) (N x : Nat) : List (Nat → R) → List (Nat → R) → Prop
  | [], W' => W' = []
  | w :: W, W' => match W' with
    | [] => False
    | w' :: W'' => (∀ j, j < N → w j = zeroAt K w' x j) ∧ Rel K N x W W''

theorem rel_len (N x : Nat) : ∀ (W W' : List (Nat → R)), Rel K N x W W' → W'.length = W.length
  | [], W', h => by rw [h]
  | _ :: W, [], h => nomatch h
  | _ :: W, _ :: W', h => congrArg (· + 1) (rel_len N x W W' h.2)

theorem lift_list (N x : Nat) (u0 : Nat → R) (Us : List (Nat → R)) (hUs : ∀ v, v ∈ Us → v x = K.zero) :
    ∀ W : List (Nat → R), (∀ w, w ∈ W → InSp K N (zeroAt K u0 x :: Us) w) →
      ∃ W', Rel K N x W W' ∧ ∀ w', w' ∈ W' → InSp K N (u0 :: Us) w'
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | w :: W, h => by
    obtain ⟨W', hr, hs⟩ := lift_list N x u0 Us hUs W (fun v hv => h v (List.Mem.tail w hv))
    obtain ⟨c, hc⟩ := inSp_lcF K N _ w (h w (List.Mem.head W))
    refine ⟨lcF K (u0 :: Us) c :: W', ⟨fun j hj => (hc j hj).trans (lcF_EU x u0 Us hUs c j), hr⟩, fun v hv => ?_⟩
    cases hv with
    | head => exact lcF_inSp K N _ c
    | tail _ hm => exact hs v hm

theorem lcF_rel (N x : Nat) : ∀ (W W' : List (Nat → R)), Rel K N x W W' → ∀ (d : Nat → R) j, j < N →
    lcF K W d j = zeroAt K (lcF K W' d) x j
  | [], W', h, d, j, _ => by rw [h]; show K.zero = cond (Nat.beq j x) K.zero K.zero; cases Nat.beq j x <;> rfl
  | _ :: W, [], h, _, _, _ => nomatch h
  | w :: W, w' :: W', h, d, j, hj => by
    show K.add (K.mul (d 0) (w j)) (lcF K W (fun i => d (i + 1)) j)
      = cond (Nat.beq j x) K.zero (K.add (K.mul (d 0) (w' j)) (lcF K W' (fun i => d (i + 1)) j))
    rw [h.1 j hj, lcF_rel N x W W' h.2 _ j hj]
    show K.add (K.mul (d 0) (cond (Nat.beq j x) K.zero (w' j))) (cond (Nat.beq j x) K.zero (lcF K W' (fun i => d (i + 1)) j)) = _
    cases Nat.beq j x
    · rfl
    · show K.add (K.mul (d 0) K.zero) K.zero = K.zero; lib_ring

theorem rel_indep (N x : Nat) (W W' : List (Nat → R)) (hr : Rel K N x W W') (hi : Indep K N W) : Indep K N W' := by
  intro d hd i hi'
  refine hi d (fun j hj => ?_) i (by rw [← rel_len N x W W' hr]; exact hi')
  rw [lcF_rel N x W W' hr d j hj]
  show cond (Nat.beq j x) K.zero (lcF K W' d j) = K.zero
  rw [hd j hj]; cases Nat.beq j x <;> rfl

theorem anyNZ_rel (F : Fld K) (N x : Nat) : ∀ (W W' : List (Nat → R)), Rel K N x W W' → ∀ j, j < N → j ≠ x →
    anyNZ F.dz W j = anyNZ F.dz W' j
  | [], W', h, _, _, _ => by rw [h]
  | _ :: W, [], h, _, _, _ => nomatch h
  | w :: W, w' :: W', h, j, hj, hjx => by
    show (!F.dz (w j) || anyNZ F.dz W j) = (!F.dz (w' j) || anyNZ F.dz W' j)
    rw [h.1 j hj, anyNZ_rel F N x W W' h.2 j hj hjx]
    show (!F.dz (cond (Nat.beq j x) K.zero (w' j)) || _) = _
    rw [beq_ne' j x hjx]; rfl

theorem suppL_eq (dz : R → Bool) (W W' : List (Nat → R)) : ∀ M, (∀ j, j < M → anyNZ dz W j = anyNZ dz W' j) →
    suppL dz W M = suppL dz W' M
  | 0, _ => rfl
  | M + 1, h => by
    show suppL dz W M + cond (anyNZ dz W M) 1 0 = suppL dz W' M + cond (anyNZ dz W' M) 1 0
    rw [suppL_eq dz W W' M (fun j hj => h j (Nat.lt_succ_of_lt hj)), h M (Nat.lt_succ_self M)]

theorem suppL_rel (dz : R → Bool) (W W' : List (Nat → R)) (x : Nat) : ∀ M, (∀ j, j < M → j ≠ x → anyNZ dz W j = anyNZ dz W' j) →
    suppL dz W' M ≤ suppL dz W M + 1
  | 0, _ => Nat.zero_le 1
  | M + 1, h => by
    show suppL dz W' M + cond (anyNZ dz W' M) 1 0 ≤ suppL dz W M + cond (anyNZ dz W M) 1 0 + 1
    cases e : Nat.beq M x
    · have hM : M ≠ x := fun q => by rw [q, LibAccSqZero.beq_self'] at e; exact Bool.noConfusion e
      rw [h M (Nat.lt_succ_self M) hM]
      have ih := suppL_rel dz W W' x M (fun j hj hx => h j (Nat.lt_succ_of_lt hj) hx)
      rw [Nat.add_right_comm]
      exact Nat.add_le_add_right ih _
    · have ex : M = x := Nat.eq_of_beq_eq_true e
      rw [suppL_eq dz W W' M (fun j hj => h j (Nat.lt_succ_of_lt hj) (fun q => by rw [q, ex] at hj; exact Nat.lt_irrefl x hj))]
      cases anyNZ dz W' M <;> cases anyNZ dz W M
      · exact Nat.le_succ _
      · exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
      · exact Nat.le_refl _
      · exact Nat.le_succ _

/-- **ms_i(E_x U) >= ms_i(U) - 1.** -/
theorem exu_ms (F : Fld K) (N x : Nat) (a a' : Nat → Nat) (haa : ∀ i, 1 ≤ i → a' i + 1 ≤ a i) (u0 : Nat → R)
    (Us : List (Nat → R)) (hUs : ∀ v, v ∈ Us → v x = K.zero) (hm : MS F N a (u0 :: Us)) :
    MS F N a' (zeroAt K u0 x :: Us) := by
  intro W hi hW hl
  obtain ⟨W', hr, hs⟩ := lift_list N x u0 Us hUs W hW
  have hl' : W'.length = W.length := rel_len N x W W' hr
  have h1 := hm W' (rel_indep N x W W' hr hi) hs (by rw [hl']; exact hl)
  rw [hl'] at h1
  have h2 := suppL_rel F.dz W W' x N (fun j hj hjx => anyNZ_rel F N x W W' hr j hj hjx)
  exact Nat.le_of_succ_le_succ (Nat.le_trans (haa _ hl) (Nat.le_trans h1 h2))

end LibAccExU

#print axioms LibAccExU.beq_ne'
#print axioms LibAccExU.lcF_EU
#print axioms LibAccExU.scnt_zero
#print axioms LibAccExU.scnt_le1
#print axioms LibAccExU.indep_single
#print axioms LibAccExU.exu_indep
#print axioms LibAccExU.Rel
#print axioms LibAccExU.rel_len
#print axioms LibAccExU.lift_list
#print axioms LibAccExU.lcF_rel
#print axioms LibAccExU.rel_indep
#print axioms LibAccExU.anyNZ_rel
#print axioms LibAccExU.suppL_eq
#print axioms LibAccExU.suppL_rel
#print axioms LibAccExU.exu_ms
