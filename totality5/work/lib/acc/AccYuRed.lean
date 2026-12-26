/-
  lib/acc/AccYuRed.lean — T46 shared library, P vs NP cell 5' (round 615, Yu ladder Y8b). Reaching Yu's support
  condition by clearing coordinates: over a field with finitely many scalars, for every list U of linear forms in N
  variables and every bound a with a i <= 4i there is a set T of at most 4|U| coordinates and an independent list B
  with MS F N a B, B inside the span of the forms with T cleared, and every cleared form in the span of B (yu_reduce).
  Each round clears the support of a witness W of failure (ms_dec): at most 4|W| coordinates; every independent list
  in the new span lifts to the old span and stays independent next to W (lift_indep), so the dimension bound drops by
  |W| (bd_step).
    lcF_msk, lcF_app, Bd, inSp_eqL, msk_msk, eqL_map, cnt_or, cnt_supp, cnt_none, lift_one, lift_all, lift_indep, le_cancel_l, bd_step,
    red_fuel, yu_reduce
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMSDec
namespace LibAccYuRed
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccVecSp (lcF InSp inSp_lcF lcF_inSp lcF_zero)
open LibAccEch2 (Indep lcF_vanish)
open LibAccMS (anyNZ suppL MS ms_mono anyNZ_false)
open LibAccElim (steinitz)
open LibAccQExt (mem_app_or len_app mem_map_inv)
open LibAccLem6 (mem_app_l mem_app_r)
open LibAccLift (mem_map_of extract)
open LibAccRm (msk cntT)
open LibAccMSDec (EqL lcF_cg ms_dec)

variable {R : Type} {K : CRing R}

theorem lcF_msk (T : Nat → Bool) : ∀ (L : List (Nat → R)) (a : Nat → R) j,
    lcF K (L.map (msk K T)) a j = msk K T (lcF K L a) j
  | [], _, j => by show K.zero = cond (T j) K.zero K.zero; cases T j <;> rfl
  | v :: L, a, j => by
    show K.add (K.mul (a 0) (cond (T j) K.zero (v j))) (lcF K (L.map (msk K T)) (fun i => a (i + 1)) j)
      = cond (T j) K.zero (K.add (K.mul (a 0) (v j)) (lcF K L (fun i => a (i + 1)) j))
    rw [lcF_msk T L (fun i => a (i + 1)) j]
    show K.add (K.mul (a 0) (cond (T j) K.zero (v j))) (cond (T j) K.zero (lcF K L (fun i => a (i + 1)) j))
      = cond (T j) K.zero (K.add (K.mul (a 0) (v j)) (lcF K L (fun i => a (i + 1)) j))
    cases T j with
    | false => rfl
    | true => show K.add (K.mul (a 0) K.zero) K.zero = K.zero; lib_ring

theorem lcF_app : ∀ (W V : List (Nat → R)) (c : Nat → R) j,
    lcF K (W ++ V) c j = K.add (lcF K W c j) (lcF K V (fun i => c (i + W.length)) j)
  | [], V, c, j => by show lcF K V c j = K.add K.zero (lcF K V c j); lib_ring
  | w :: W, V, c, j => by
    show K.add (K.mul (c 0) (w j)) (lcF K (W ++ V) (fun i => c (i + 1)) j)
      = K.add (K.add (K.mul (c 0) (w j)) (lcF K W (fun i => c (i + 1)) j)) (lcF K V (fun i => c (i + (W.length + 1))) j)
    rw [lcF_app W V (fun i => c (i + 1)) j]
    show K.add (K.mul (c 0) (w j)) (K.add (lcF K W (fun i => c (i + 1)) j) (lcF K V (fun i => c (i + W.length + 1)) j))
      = K.add (K.add (K.mul (c 0) (w j)) (lcF K W (fun i => c (i + 1)) j)) (lcF K V (fun i => c (i + W.length + 1)) j)
    lib_ring

/-- Every independent list in the span has at most k elements. -/
def Bd (K : CRing R) (N k : Nat) (L : List (Nat → R)) : Prop :=
  ∀ V : List (Nat → R), Indep K N V → (∀ v, v ∈ V → InSp K N L v) → V.length ≤ k

theorem inSp_eqL (N : Nat) (L L2 : List (Nat → R)) (h : ∀ v, v ∈ L → ∃ v2, v2 ∈ L2 ∧ ∀ j, j < N → v j = v2 j) :
    ∀ u, InSp K N L u → InSp K N L2 u := by
  intro u hu
  induction hu with
  | zero => exact InSp.zero
  | gen v hv => obtain ⟨v2, h2, e⟩ := h v hv; exact InSp.congr _ _ (InSp.gen v2 h2) (fun j hj => (e j hj).symm)
  | add v w _ _ i1 i2 => exact InSp.add _ _ i1 i2
  | smul c v _ i1 => exact InSp.smul c _ i1
  | congr v w _ he i1 => exact InSp.congr _ _ i1 he

theorem msk_msk (A B : Nat → Bool) (u : Nat → R) (j : Nat) :
    msk K A (msk K B u) j = msk K (fun i => B i || A i) u j := by
  show cond (A j) K.zero (cond (B j) K.zero (u j)) = cond (B j || A j) K.zero (u j)
  cases B j <;> cases A j <;> rfl

theorem cnt_or (A B : Nat → Bool) : ∀ n, cntT (fun j => A j || B j) n ≤ cntT A n + cntT B n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cntT (fun j => A j || B j) n + cond (A n || B n) 1 0 ≤ (cntT A n + cond (A n) 1 0) + (cntT B n + cond (B n) 1 0)
    have ih := cnt_or A B n
    have e : (cntT A n + cond (A n) 1 0) + (cntT B n + cond (B n) 1 0) = (cntT A n + cntT B n) + (cond (A n) 1 0 + cond (B n) 1 0) := by
      generalize cntT A n = x; generalize cntT B n = y; generalize cond (A n) 1 0 = p; generalize cond (B n) 1 0 = q; lib_nat
    rw [e]
    refine Nat.add_le_add ih ?_
    cases A n <;> cases B n
    · exact Nat.le_refl 0
    · exact Nat.le_refl 1
    · exact Nat.le_refl 1
    · exact Nat.le_succ 1

theorem cnt_supp (dz : R → Bool) (W : List (Nat → R)) : ∀ n, cntT (fun j => anyNZ dz W j) n = suppL dz W n
  | 0 => rfl
  | n + 1 => by
    show cntT (fun j => anyNZ dz W j) n + cond (anyNZ dz W n) 1 0 = suppL dz W n + cond (anyNZ dz W n) 1 0
    rw [cnt_supp dz W n]

theorem cnt_none : ∀ n, cntT (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by show cntT (fun _ => false) n + 0 = 0; rw [cnt_none n]

/-- A vector of the cleared span lifts to the old span. -/
theorem lift_one (N : Nat) (T : Nat → Bool) (L : List (Nat → R)) (v : Nat → R) (h : InSp K N (L.map (msk K T)) v) :
    ∃ v', InSp K N L v' ∧ ∀ j, j < N → v j = msk K T v' j := by
  obtain ⟨a, ha⟩ := inSp_lcF K N _ v h
  exact ⟨lcF K L a, lcF_inSp K N L a, fun j hj => (ha j hj).trans (lcF_msk T L a j)⟩

theorem lift_all (N : Nat) (T : Nat → Bool) (L : List (Nat → R)) : ∀ V : List (Nat → R), (∀ v, v ∈ V → InSp K N (L.map (msk K T)) v) →
    ∃ V' : List (Nat → R), V'.length = V.length ∧ (∀ v, v ∈ V' → InSp K N L v) ∧ EqL N V (V'.map (msk K T))
  | [], _ => ⟨[], rfl, (fun _ h => nomatch h), EqL.nil⟩
  | v :: V, h => by
    obtain ⟨V', hl, hs, hE⟩ := lift_all N T L V (fun x hx => h x (List.Mem.tail v hx))
    obtain ⟨v', hv', e⟩ := lift_one N T L v (h v (List.Mem.head V))
    refine ⟨v' :: V', congrArg (· + 1) hl, fun x hx => ?_, EqL.cons _ _ _ _ e hE⟩
    cases hx with
    | head => exact hv'
    | tail _ h2 => exact hs x h2

/-- **W next to lifted independent vectors stays independent.** -/
theorem lift_indep (_F : Fld K) (N : Nat) (W V V' : List (Nat → R)) (T : Nat → Bool)
    (hW : Indep K N W) (hT : ∀ j, T j = false → ∀ w, w ∈ W → w j = K.zero)
    (hV : Indep K N V) (hE : EqL N V (V'.map (msk K T))) (hl : V'.length = V.length) : Indep K N (W ++ V') := by
  intro c hc i hi
  have hz : ∀ j, j < N → lcF K V (fun i => c (i + W.length)) j = K.zero := by
    intro j hj
    rw [LibAccMSDec.lcF_eqL N V _ hE _ j hj, lcF_msk]
    show cond (T j) K.zero (lcF K V' (fun i => c (i + W.length)) j) = K.zero
    cases eT : T j with
    | true => rfl
    | false =>
      show lcF K V' (fun i => c (i + W.length)) j = K.zero
      have q := hc j hj
      rw [lcF_app, lcF_vanish K j W c (hT j eT)] at q
      have q' : K.add K.zero (lcF K V' (fun i => c (i + W.length)) j) = K.zero := q
      rw [← q']; lib_ring
  have hc2 : ∀ i', i' < V'.length → c (i' + W.length) = K.zero := fun i' h' => hV _ hz i' (by rw [← hl]; exact h')
  have hw0 : ∀ j, j < N → lcF K W c j = K.zero := by
    intro j hj
    have q := hc j hj
    rw [lcF_app, lcF_cg V' (fun i => c (i + W.length)) (fun _ => K.zero) hc2 j, lcF_zero K V' j] at q
    have q' : K.add (lcF K W c j) K.zero = K.zero := q
    rw [← q']; lib_ring
  rw [len_app] at hi
  cases Nat.lt_or_ge i W.length with
  | inl h => exact hW c hw0 i h
  | inr h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [← hd, Nat.add_comm]
    refine hc2 d ?_
    have q : W.length + d < W.length + V'.length := by rw [hd]; exact hi
    exact Nat.lt_of_add_lt_add_left q

theorem le_cancel_l : ∀ a x y : Nat, a + x ≤ a + y → x ≤ y
  | 0, x, y, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, x, y, h => by
    rw [Nat.add_right_comm a 1 x, Nat.add_right_comm a 1 y] at h
    exact le_cancel_l a x y (Nat.le_of_succ_le_succ h)

/-- **The dimension bound drops by |W|.** -/
theorem bd_step (F : Fld K) (_h1 : F.dz K.one = false) (N d : Nat) (L W : List (Nat → R))
    (hB : Bd K N (W.length + d) L) (hW : Indep K N W) (hWs : ∀ w, w ∈ W → InSp K N L w) :
    Bd K N d (L.map (msk K (fun j => anyNZ F.dz W j))) := by
  intro V hV hVs
  obtain ⟨V', hl, hs, hE⟩ := lift_all N _ L V hVs
  have hi := lift_indep F N W V V' (fun j => anyNZ F.dz W j) hW (fun j e w hw => anyNZ_false F W j e w hw) hV hE hl
  have q := hB (W ++ V') hi (fun x hx => by
    cases mem_app_or W V' x hx with
    | inl h => exact hWs x h
    | inr h => exact hs x h)
  rw [len_app, hl] at q
  exact le_cancel_l W.length V.length d q

/-- The reduction, by fuel. -/
theorem red_fuel (F : Fld K) (h1 : F.dz K.one = false) (sc : List R) (hsc : ∀ c, c ∈ sc) (N : Nat) (a : Nat → Nat)
    (ha : ∀ i, a i ≤ 4 * i) : ∀ f k (L : List (Nat → R)), k ≤ f → Bd K N k L →
    ∃ T B, cntT T N ≤ 4 * k ∧ Indep K N B ∧ MS F N a B ∧ (∀ b, b ∈ B → InSp K N (L.map (msk K T)) b) ∧
      ∀ u, u ∈ L → InSp K N B (msk K T u) := by
  intro f
  induction f with
  | zero =>
    intro k L hk hB
    cases ms_dec F h1 sc hsc N a L with
    | inr q =>
      obtain ⟨W, hW, hWs, hl, _⟩ := q
      exact absurd (Nat.le_trans hl (Nat.le_trans (hB W hW hWs) hk)) (Nat.not_succ_le_zero 0)
    | inl hm =>
      obtain ⟨B, hiB, hsub, hspan⟩ := extract F N L
      refine ⟨fun _ => false, B, (by rw [cnt_none]; exact Nat.zero_le _), hiB, ms_mono F N a L B hm (fun b hb => InSp.gen b (hsub b hb)), fun b hb => ?_, fun u hu => hspan u hu⟩
      exact InSp.congr _ _ (InSp.gen _ (mem_map_of (msk K (fun _ => false)) L b (hsub b hb))) (fun _ _ => rfl)
  | succ f ih =>
    intro k L hk hB
    cases ms_dec F h1 sc hsc N a L with
    | inl hm =>
      obtain ⟨B, hiB, hsub, hspan⟩ := extract F N L
      refine ⟨fun _ => false, B, (by rw [cnt_none]; exact Nat.zero_le _), hiB, ms_mono F N a L B hm (fun b hb => InSp.gen b (hsub b hb)), fun b hb => ?_, fun u hu => hspan u hu⟩
      exact InSp.congr _ _ (InSp.gen _ (mem_map_of (msk K (fun _ => false)) L b (hsub b hb))) (fun _ _ => rfl)
    | inr q =>
      obtain ⟨W, hW, hWs, hl, hs⟩ := q
      obtain ⟨d, hd⟩ := Nat.le.dest (hB W hW hWs)
      have hB' : Bd K N (W.length + d) L := by rw [hd]; exact hB
      have hdf : d ≤ f := by
        have q2 : W.length + d ≤ f + 1 := by rw [hd]; exact hk
        have q3 : d + 1 ≤ W.length + d := by rw [Nat.add_comm d 1]; exact Nat.add_le_add_right hl d
        exact Nat.le_of_succ_le_succ (Nat.le_trans q3 q2)
      let TW : Nat → Bool := fun j => anyNZ F.dz W j
      obtain ⟨T', B, hc, hiB, hmB, hBs, hUs⟩ := ih d (L.map (msk K TW)) hdf (bd_step F h1 N d L W hB' hW hWs)
      refine ⟨fun j => TW j || T' j, B, ?_, hiB, hmB, fun b hb => ?_, fun u hu => ?_⟩
      · have c1 := cnt_or TW T' N
        rw [cnt_supp F.dz W N] at c1
        have s4 : suppL F.dz W N ≤ 4 * W.length := Nat.le_trans (Nat.le_of_lt hs) (ha W.length)
        have e : 4 * k = 4 * W.length + 4 * d := by rw [← hd]; lib_nat
        rw [e]
        exact Nat.le_trans c1 (Nat.add_le_add s4 hc)
      · refine inSp_eqL N _ _ (fun v hv => ?_) b (hBs b hb)
        obtain ⟨v0, hv0, e0⟩ := mem_map_inv _ _ v hv
        obtain ⟨u, hu, e1⟩ := mem_map_inv _ _ v0 hv0
        refine ⟨msk K (fun j => TW j || T' j) u, mem_map_of _ L u hu, fun j _ => ?_⟩
        rw [e0, e1]; exact msk_msk T' TW u j
      · exact InSp.congr _ _ (hUs _ (mem_map_of _ L u hu)) (fun j _ => msk_msk T' TW u j)

/-- **Reaching Yu's condition by clearing at most 4|U| coordinates.** -/
theorem yu_reduce (F : Fld K) (h1 : F.dz K.one = false) (sc : List R) (hsc : ∀ c, c ∈ sc) (N : Nat) (a : Nat → Nat)
    (ha : ∀ i, a i ≤ 4 * i) (U : List (Nat → R)) :
    ∃ T B, cntT T N ≤ 4 * U.length ∧ Indep K N B ∧ MS F N a B ∧ (∀ b, b ∈ B → InSp K N (U.map (msk K T)) b) ∧
      ∀ u, u ∈ U → InSp K N B (msk K T u) :=
  red_fuel F h1 sc hsc N a ha U.length U.length U (Nat.le_refl _) (fun V hV hVs => steinitz F h1 N U V hV hVs)

end LibAccYuRed

#print axioms LibAccYuRed.lcF_msk
#print axioms LibAccYuRed.lcF_app
#print axioms LibAccYuRed.Bd
#print axioms LibAccYuRed.inSp_eqL
#print axioms LibAccYuRed.msk_msk
#print axioms LibAccYuRed.cnt_or
#print axioms LibAccYuRed.cnt_supp
#print axioms LibAccYuRed.cnt_none
#print axioms LibAccYuRed.lift_one
#print axioms LibAccYuRed.lift_all
#print axioms LibAccYuRed.lift_indep
#print axioms LibAccYuRed.le_cancel_l
#print axioms LibAccYuRed.bd_step
#print axioms LibAccYuRed.red_fuel
#print axioms LibAccYuRed.yu_reduce
