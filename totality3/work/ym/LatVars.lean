/-
  ym/LatVars — T45C-g7d step 5e: the half polynomial A of WSplit lives on the plane and lower links, and reflection
  positivity holds for F times any polynomial in A.
    vars_sumR, vars_mpSum, vars_pow       variables of sums and powers
    CMOK, cm_mul, cm_star, cm_plaq        matrices whose entries (i, j < N) have variables in P
    cm_var, lm_ok                         the matrix of a plane or lower link
    spl_t, spl_s                          time-like links below H and space-like links up to time H are plane or lower
    vars_Tq, vars_Sq, vars_At, vars_A     the variables of A
    rp_polyA                              ∫ (F · E) · θ(F · E) ≥ 0 for F on the plane and lower links and
                                          E = Σ_{k ≤ M} c_k A^k
  Lean 4 core only, no axioms.
-/
import ym.LatSides
import ym.WSplit

namespace LatVars

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI ThetaDep Sides SideRules
  LatSides LatPlaq PlaqEv TorusSh Seeds Open.YangMillsC.RatORing

/-! ## variables of sums, products and matrices -/

theorem vars_nil (P : Nat → Prop) : VarsIn P [] := fun _ h => nomatch h

theorem vars_neg (P : Nat → Prop) (F : MP) (h : VarsIn P F) : VarsIn P (mpNeg F) :=
  vars_scale P _ [] (fun _ hu => nomatch hu) F h

theorem vars_sumR (P : Nat → Prop) (f : Nat → MP) : ∀ n, (∀ k, k < n → VarsIn P (f k)) → VarsIn P (sumR f n)
  | 0, _ => vars_nil P
  | n + 1, h => vars_app P _ _ (vars_sumR P f n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem vars_mpSum (P : Nat → Prop) : ∀ l : List MP, (∀ x, x ∈ l → VarsIn P x) → VarsIn P (mpSum l)
  | [], _ => vars_nil P
  | x :: l, h => vars_app P _ _ (h x (List.Mem.head _)) (vars_mpSum P l (fun y hy => h y (List.Mem.tail _ hy)))

theorem vars_pow (P : Nat → Prop) (p : MP) (hp : VarsIn P p) : ∀ n, VarsIn P (mpPow p n)
  | 0 => fun t ht u hu => by
    change t ∈ [(oneQ, ([] : List Nat))] at ht
    cases ht with
    | head => exact nomatch hu
    | tail _ h => exact nomatch h
  | n + 1 => vars_mul P _ _ (vars_pow P p hp n) hp

theorem vars_range (P : Nat → Prop) (n : Nat) (f : Nat → MP) (h : ∀ k, k < n → VarsIn P (f k)) :
    VarsIn P (mpSum ((List.range n).map f)) :=
  vars_mpSum P _ (fun x hx => by
    obtain ⟨k, hk, ek⟩ := TorusRefl.mem_map_inv f x _ hx
    rw [ek]; exact h k (TorusRefl.mem_range' hk))

theorem vars_cond (P : Nat → Prop) (b : Bool) (X Y : MP) (hX : b = true → VarsIn P X) (hY : b = false → VarsIn P Y) :
    VarsIn P (cond b X Y) := by
  cases b
  · exact hY rfl
  · exact hX rfl

/-- the entries (i, j < N) of a matrix have their variables in P -/
def CMOK (P : Nat → Prop) (N : Nat) (A : CM) : Prop :=
  ∀ i j, i < N → j < N → VarsIn P (A i j).1 ∧ VarsIn P (A i j).2

theorem cm_mul (P : Nat → Prop) (N : Nat) (A B : CM) (hA : CMOK P N A) (hB : CMOK P N B) : CMOK P N (cmMul N A B) :=
  fun i j hi hj =>
    ⟨vars_sumR P _ N (fun k hk => vars_app P _ _ (vars_mul P _ _ (hA i k hi hk).1 (hB k j hk hj).1)
        (vars_neg P _ (vars_mul P _ _ (hA i k hi hk).2 (hB k j hk hj).2))),
     vars_sumR P _ N (fun k hk => vars_app P _ _ (vars_mul P _ _ (hA i k hi hk).1 (hB k j hk hj).2)
        (vars_mul P _ _ (hA i k hi hk).2 (hB k j hk hj).1))⟩

theorem cm_star (P : Nat → Prop) (N : Nat) (A : CM) (hA : CMOK P N A) : CMOK P N (cmStar A) :=
  fun i j hi hj => ⟨(hA j i hj hi).1, vars_neg P _ (hA j i hj hi).2⟩

theorem cm_plaq (P : Nat → Prop) (N : Nat) (A B C D : CM) (hA : CMOK P N A) (hB : CMOK P N B) (hC : CMOK P N C)
    (hD : CMOK P N D) : CMOK P N (plaqCM N A B C D) :=
  cm_mul P N _ _ (cm_mul P N _ _ (cm_mul P N _ _ hA hB) (cm_star P N _ hC)) (cm_star P N _ hD)

theorem vars_reTr (P : Nat → Prop) (N : Nat) (A : CM) (hA : CMOK P N A) : VarsIn P (reTr N A) :=
  vars_sumR P _ N (fun i hi => (hA i i hi hi).1)

theorem two_lt (a M : Nat) (h : a < M) : 2 * a + 1 < 2 * M := by
  obtain ⟨c, ec⟩ := LibNatSub.le_ex h
  rw [ec, show 2 * (a + 1 + c) = (2 * a + 1 + 1) + 2 * c by lib_nat]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

/-- **the matrix of variables of a block** -/
theorem cm_var (P : Nat → Prop) (N d : Nat) (hP : ∀ r, r < 2 * N * N → P (d * (2 * N * N) + r)) :
    CMOK P N (cmVar N (d * (2 * N * N))) := fun i j hi hj => by
  have h1 : i * N + j < N * N := TorusRefl.stack hi hj
  have h2 : 2 * (i * N + j) + 1 < 2 * N * N := by
    rw [show 2 * N * N = 2 * (N * N) by lib_nat]; exact two_lt _ _ h1
  refine ⟨vars_mpV P _ (hP _ (Nat.lt_of_succ_lt h2)), ?_⟩
  show VarsIn P (mpV (d * (2 * N * N) + 2 * (i * N + j) + 1))
  rw [Nat.add_assoc]
  exact vars_mpV P _ (hP _ h2)

/-! ## the plane and lower links -/

/-- the variables of the plane and lower links -/
def PL (N H : Nat) (u : Nat) : Prop :=
  BlkDep.blkOK (2 * N * N) (sideL (sP H) H) u = true ∨ BlkDep.blkOK (2 * N * N) (sideL (SideRules.sL H) H) u = true

def SPL (H t μ : Nat) : Prop := sP H t μ = true ∨ SideRules.sL H t μ = true

theorem spl_t (H t : Nat) (ht : t < H) : SPL H t 0 := by
  refine Or.inr ?_
  unfold SideRules.sL; rw [HaarSwap.blt_t ht]; rfl

theorem sP_zero (H μ : Nat) (hμ0 : μ ≠ 0) : sP H 0 μ = true := by
  unfold sP; rw [SMatLook.beq_f hμ0]; rfl

theorem sP_top (H μ : Nat) (hμ0 : μ ≠ 0) : sP H H μ = true := by
  unfold sP; rw [SMatLook.beq_f hμ0, WSplit.beq_self H]; cases Nat.beq H 0 <;> rfl

theorem sL_mid (H t μ : Nat) (hμ0 : μ ≠ 0) (hl : t + 1 < H) : SideRules.sL H (t + 1) μ = true := by
  unfold SideRules.sL; rw [SMatLook.beq_f hμ0, SMatLook.beq_f (fun e : t + 1 = 0 => Nat.noConfusion e), HaarSwap.blt_t hl]; rfl

theorem spl_s (H t μ : Nat) (hμ0 : μ ≠ 0) (ht : t ≤ H) : SPL H t μ := by
  cases t with
  | zero => exact Or.inl (sP_zero H μ hμ0)
  | succ t =>
    cases Nat.lt_or_ge (t + 1) H with
    | inl hl => exact Or.inr (sL_mid H t μ hμ0 hl)
    | inr hg =>
      have e : t + 1 = H := Nat.le_antisymm ht hg
      refine Or.inl ?_
      rw [e]; exact sP_top H μ hμ0

theorem lm_ok (N H t c1 c2 c3 μ : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (hμ : μ < 4) (hs : SPL H t μ) : CMOK (PL N H) N (LM N H t c1 c2 c3 μ) :=
  cm_var (PL N H) N _ (fun r hr => by
    cases hs with
    | inl hp =>
      refine Or.inl (blkOK_of_nth _ _ _ r hr ?_)
      exact (nth_sideL _ H t c1 c2 c3 μ ht h1 h2 h3 hμ).trans hp
    | inr hl =>
      refine Or.inr (blkOK_of_nth _ _ _ r hr ?_)
      exact (nth_sideL _ H t c1 c2 c3 μ ht h1 h2 h3 hμ).trans hl)

/-! ## the variables of A -/

theorem vars_Tq (N H t c1 c2 c3 ν d1 d2 d3 : Nat) (ht : t < H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν0 : ν ≠ 0) (hν : ν < 4) :
    VarsIn (PL N H) (WSplit.Tq N H t c1 c2 c3 ν d1 d2 d3) := by
  have hH := H_lt H t ht
  have ht2 : t < 2 * H := Nat.lt_trans ht hH
  have hn : nxt H t ≤ H := by rw [nxt_succ H t (Nat.lt_of_le_of_lt ht hH)]; exact ht
  unfold WSplit.Tq
  refine vars_reTr _ N _ (cm_plaq _ N _ _ _ _ (lm_ok N H t c1 c2 c3 0 ht2 h1 h2 h3 (by decide) (spl_t H t ht))
    (lm_ok N H _ c1 c2 c3 ν (nxt_lt H t ht2) h1 h2 h3 hν (spl_s H _ ν hν0 hn))
    (lm_ok N H t d1 d2 d3 0 ht2 k1 k2 k3 (by decide) (spl_t H t ht))
    (lm_ok N H t c1 c2 c3 ν ht2 h1 h2 h3 hν (spl_s H t ν hν0 (Nat.le_of_lt ht))))

theorem vars_Sq (N H t c1 c2 c3 μ ν p1 p2 p3 q1 q2 q3 : Nat) (ht : t ≤ H) (ht2 : t < 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H)
    (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) (hμ0 : μ ≠ 0) (hμ : μ < 4) (hν0 : ν ≠ 0) (hν : ν < 4) :
    VarsIn (PL N H) (WSplit.Sq N H t c1 c2 c3 μ ν p1 p2 p3 q1 q2 q3) := by
  unfold WSplit.Sq
  exact vars_reTr _ N _ (cm_plaq _ N _ _ _ _ (lm_ok N H t c1 c2 c3 μ ht2 h1 h2 h3 hμ (spl_s H t μ hμ0 ht))
    (lm_ok N H t p1 p2 p3 ν ht2 k1 k2 k3 hν (spl_s H t ν hν0 ht))
    (lm_ok N H t q1 q2 q3 μ ht2 l1 l2 l3 hμ (spl_s H t μ hμ0 ht))
    (lm_ok N H t c1 c2 c3 ν ht2 h1 h2 h3 hν (spl_s H t ν hν0 ht)))

theorem vars_P3 (P : Nat → Prop) (H : Nat) (f : Nat → Nat → Nat → MP)
    (h : ∀ c1 c2 c3, c1 < 2 * H → c2 < 2 * H → c3 < 2 * H → VarsIn P (f c1 c2 c3)) : VarsIn P (WSplit.P3 H f) :=
  vars_range P _ _ (fun c1 h1 => vars_range P _ _ (fun c2 h2 => vars_range P _ _ (fun c3 h3 => h c1 c2 c3 h1 h2 h3)))

theorem vars_TP (N H t : Nat) (ht : t < H) : VarsIn (PL N H) (WSplit.P3 H (WSplit.TP N H t)) :=
  vars_P3 _ H _ (fun c1 c2 c3 h1 h2 h3 =>
    vars_app _ _ _ (vars_Tq N H t c1 c2 c3 1 _ c2 c3 ht h1 h2 h3 (nxt_lt H c1 h1) h2 h3 (by decide) (by decide))
      (vars_app _ _ _ (vars_Tq N H t c1 c2 c3 2 c1 _ c3 ht h1 h2 h3 h1 (nxt_lt H c2 h2) h3 (by decide) (by decide))
        (vars_app _ _ _ (vars_Tq N H t c1 c2 c3 3 c1 c2 _ ht h1 h2 h3 h1 h2 (nxt_lt H c3 h3) (by decide) (by decide))
          (vars_nil _))))

theorem vars_SP (N H t : Nat) (ht : t ≤ H) (ht2 : t < 2 * H) : VarsIn (PL N H) (WSplit.P3 H (WSplit.SP N H t)) :=
  vars_P3 _ H _ (fun c1 c2 c3 h1 h2 h3 =>
    vars_app _ _ _ (vars_Sq N H t c1 c2 c3 1 2 _ c2 c3 c1 _ c3 ht ht2 h1 h2 h3 (nxt_lt H c1 h1) h2 h3 h1 (nxt_lt H c2 h2) h3
        (by decide) (by decide) (by decide) (by decide))
      (vars_app _ _ _ (vars_Sq N H t c1 c2 c3 1 3 _ c2 c3 c1 c2 _ ht ht2 h1 h2 h3 (nxt_lt H c1 h1) h2 h3 h1 h2
          (nxt_lt H c3 h3) (by decide) (by decide) (by decide) (by decide))
        (vars_app _ _ _ (vars_Sq N H t c1 c2 c3 2 3 c1 _ c3 c1 c2 _ ht ht2 h1 h2 h3 h1 (nxt_lt H c2 h2) h3 h1 h2
            (nxt_lt H c3 h3) (by decide) (by decide) (by decide) (by decide))
          (vars_nil _))))

theorem onPl_le (H t : Nat) (h : WSplit.onPl H t = true) : t ≤ H := by
  unfold WSplit.onPl at h
  cases e : Nat.beq t 0 with
  | true => rw [SMatLook.beq_t e]; exact Nat.zero_le H
  | false =>
    rw [e] at h
    exact Nat.le_of_eq (SMatLook.beq_t h)

theorem vars_At (N H t : Nat) (ht2 : t < 2 * H) : VarsIn (PL N H) (WSplit.At N H t) := by
  unfold WSplit.At
  refine vars_app _ _ _ (vars_cond _ _ _ _ (fun e => vars_TP N H t (WSplit.lt_of_blt e)) (fun _ => vars_nil _)) ?_
  refine vars_cond _ _ _ _ (fun e => vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_SP N H t (onPl_le H t e) ht2))
    (fun _ => vars_cond _ _ _ _ (fun e => vars_SP N H t (Nat.le_of_lt (WSplit.lt_of_blt e)) ht2) (fun _ => vars_nil _))

/-- **A lives on the plane and lower links** -/
theorem vars_A (N H : Nat) : VarsIn (PL N H) (WSplit.Apoly N H) :=
  vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_range _ _ _ (fun t ht => vars_At N H t ht))

/-! ## reflection positivity for polynomials in A -/

/-- E = Σ_{k ≤ M} c_k A^k -/
def polyA (N H M : Nat) (cs : Nat → Q) : MP :=
  mpSum ((List.range (M + 1)).map fun k => mpScale (cs k) [] (mpPow (WSplit.Apoly N H) k))

theorem vars_polyA (N H M : Nat) (cs : Nat → Q) : VarsIn (PL N H) (polyA N H M cs) :=
  vars_range _ _ _ (fun k _ => vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_pow _ _ (vars_A N H) k))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **∫ (F · E) · θ(F · E) ≥ 0** for F on the plane and lower links and E a polynomial in A -/
theorem rp_polyA (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (hB : 0 < 2 * G.N * G.N)
    (F : MP) (hF : VarsIn (PL G.N H) F) (M : Nat) (cs : Nat → Q) :
    ratO.le ratR.zero (integN G h (nLinks H) (mpMul (mpMul F (polyA G.N H M cs))
      (subst (sθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H)) (mpMul F (polyA G.N H M cs))))) :=
  lat_rp G h hh hgrp hOX H hB _ (vars_mul _ _ _ hF (vars_polyA G.N H M cs))

end

end LatVars

#print axioms LatVars.vars_nil
#print axioms LatVars.vars_neg
#print axioms LatVars.vars_sumR
#print axioms LatVars.vars_mpSum
#print axioms LatVars.vars_pow
#print axioms LatVars.vars_range
#print axioms LatVars.vars_cond
#print axioms LatVars.cm_mul
#print axioms LatVars.cm_star
#print axioms LatVars.cm_plaq
#print axioms LatVars.vars_reTr
#print axioms LatVars.two_lt
#print axioms LatVars.cm_var
#print axioms LatVars.spl_t
#print axioms LatVars.sP_zero
#print axioms LatVars.sP_top
#print axioms LatVars.sL_mid
#print axioms LatVars.spl_s
#print axioms LatVars.lm_ok
#print axioms LatVars.vars_Tq
#print axioms LatVars.vars_Sq
#print axioms LatVars.vars_P3
#print axioms LatVars.vars_TP
#print axioms LatVars.vars_SP
#print axioms LatVars.onPl_le
#print axioms LatVars.vars_At
#print axioms LatVars.vars_A
#print axioms LatVars.vars_polyA
#print axioms LatVars.rp_polyA
