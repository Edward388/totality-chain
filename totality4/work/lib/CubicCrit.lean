/-
  lib/CubicCrit.lean — T46 shared library, cycle 48: cubic residue criterion (cubic analogue of Euler's criterion).

  p = 2m + 3 prime, p − 1 = 3e, 𝔽_p = LibMod.znR (k m):
    dist_cnt          an element of a duplicate-free list occurs exactly once
    sum_ind_len       Σ_{x∈l} [p x] = |filt p l|
    fiber_sum         L duplicate-free and f(U) ⊆ L ⇒ |U| = Σ_{c∈L} #{b ∈ U : f b = c}
    fiber_le3         c ≠ 0 ⇒ #{b ≠ 0 : b³ = c} ≤ 3          (roots of x³ − c)
    cubic_criterion   a ≠ 0 ⇒ (a^((p−1)/3) = 1 ↔ ∃ b, b³ = a)
  Proof (hard direction): the cube map sends the 3e units to roots of x^e − 1 (at most e of them). If it misses a, the image lies in at most e − 1 values
  with fibers of size ≤ 3, so 3e ≤ 3(e − 1), a contradiction.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cubic
import lib.Distinct

namespace LibCubicCrit
open DetChain LibRing LibSum LibSemi LibMod LibZp LibPoly LibEulerCrit LibNonRes LibLegSum LibDist LibCubic

/-! ## Counting tools -/

section Count
variable {A : Type} [DecidableEq A]

theorem cnt_zero (x : A) : ∀ l : List A, (∀ y, y ∈ l → y ≠ x) → cnt x l = 0
  | [], _ => rfl
  | a :: l, h => by
    show indK natS (decide (a = x)) + cnt x l = 0
    rw [decide_eq_false (h a (.head l)), cnt_zero x l (fun y hy => h y (.tail a hy))]; rfl

theorem dist_cnt (x : A) : ∀ l : List A, Dist l → x ∈ l → cnt x l = 1
  | [], _, h => nomatch h
  | a :: l, ⟨h1, h2⟩, hx => by
    show indK natS (decide (a = x)) + cnt x l = 1
    by_cases e : a = x
    · rw [decide_eq_true e, cnt_zero x l (fun y hy => by rw [← e]; exact h1 y hy)]; rfl
    · rw [decide_eq_false e]
      cases hx with
      | head => exact absurd rfl e
      | tail _ hx' => rw [dist_cnt x l h2 hx']; rfl

omit [DecidableEq A] in
theorem sum_ind_len (p : A → Bool) : ∀ l : List A, sum natS (fun x => indK natS (p x)) l = (filt p l).length
  | [] => rfl
  | a :: l => by
    show indK natS (p a) + sum natS (fun x => indK natS (p x)) l = (filt p (a :: l)).length
    rw [sum_ind_len p l]
    have e : filt p (a :: l) = cond (p a) (a :: filt p l) (filt p l) := rfl
    rw [e]
    cases p a
    · show 0 + (filt p l).length = (filt p l).length; rw [FTAChain.nzero_add]
    · show 1 + (filt p l).length = (filt p l).length + 1; lib_nat

omit [DecidableEq A] in
theorem len_eq_sum_one : ∀ l : List A, l.length = sum natS (fun _ => 1) l
  | [] => rfl
  | _ :: l => by show l.length + 1 = 1 + sum natS (fun _ => 1) l; rw [len_eq_sum_one l]; lib_nat

omit [DecidableEq A] in
/-- **Fiber decomposition.** -/
theorem fiber_sum {B : Type} [DecidableEq B] (f : A → B) (U : List A) (L : List B) (hL : Dist L)
    (hin : ∀ b, b ∈ U → f b ∈ L) :
    U.length = sum natS (fun c => sum natS (fun b => indK natS (decide (f b = c))) U) L := by
  rw [len_eq_sum_one U, ← sum_swap natS]
  apply sum_ext_mem natS
  intro b hb
  show 1 = sum natS (fun c => indK natS (decide (f b = c))) L
  have : ∀ c, indK natS (decide (f b = c)) = indK natS (decide (c = f b)) := by
    intro c; rw [LibGS.decide_congr (p := f b = c) (q := c = f b) Eq.symm Eq.symm]
  rw [sum_ext natS _ _ this]
  exact (dist_cnt (f b) L hL (hin b hb)).symm

end Count

/-! ## 𝔽_p -/

variable (m e : Nat) (hp : Prime1 (k m)) (he : k m = 3 * e)
theorem one_ne_zero' : (F m).one ≠ (F m).zero := by
  intro e0
  have := congrArg Subtype.val e0
  have e1 : ((F m).one).val = 1 := val_mk m 1 (one_lt m)
  rw [e1] at this; exact Nat.noConfusion this

include hp

/-- Root count: if the elements of a duplicate-free l are all roots of x^(d+1) = c (c ≠ 0), then |l| ≤ d + 1. -/
theorem roots_xd (d : Nat) (c : ZN (k m)) (hc : c ≠ (F m).zero) (l : List (ZN (k m))) (hd : Dist l)
    (hr : ∀ x, x ∈ l → pw (F m) x (d + 1) = c) : l.length ≤ d + 1 := by
  let K := F m
  let P : List (ZN (k m)) := addP K [K.neg c] (monoP K (d + 1))
  have evP : ∀ x, ev K P x = sub K (pw K x (d + 1)) c := by
    intro x
    show ev K (addP K [K.neg c] (monoP K (d + 1))) x = _
    rw [ev_addP, ev_monoP]
    show K.add (K.add (K.neg c) (K.mul x K.zero)) (pw K x (d + 1)) = _
    lib_ring
  have lenP : P.length = d + 1 + 1 := by
    show (monoP K d).length + 1 = d + 1 + 1; rw [len_monoP]
  have notZ : ¬ AllZ K P := by
    intro hz
    have h0 : K.add (K.neg c) K.zero = K.zero := hz.1
    apply hc
    have e1 : c = K.neg (K.add (K.neg c) K.zero) := by lib_ring
    rw [e1, h0]; lib_ring
  have := roots_lt K (zp_noZD (k m) hp) P l notZ hd (fun x hx => by rw [evP, hr x hx]; lib_ring)
  rw [lenP] at this
  exact Nat.le_of_lt_succ this

include he

/-- **Cubic residue criterion.** a ≠ 0 ⇒ (a^e = 1 ↔ ∃ b, b³ = a), p − 1 = 3e. -/
theorem cubic_criterion (a : ZN (k m)) (ha : a ≠ (F m).zero) :
    pw (F m) a e = (F m).one ↔ ∃ b, pw (F m) b 3 = a := by
  let K := F m
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.succ_pred_eq_of_pos (e_pos m e he)).symm⟩
  constructor
  · intro h
    let U := nzs m (k m)
    let cube : ZN (k m) → ZN (k m) := fun b => pw K b 3
    cases some_or_all (fun b => cube b ≠ a) U with
    | inr hx =>
      obtain ⟨b, _, hb⟩ := hx
      exact ⟨b, by by_cases e2 : cube b = a; exact e2; exact absurd e2 hb⟩
    | inl hall =>
      exfalso
      -- R = units with x^e = 1, L = R with a removed
      let R := filt (fun x => decide (pw K x (e' + 1) = K.one)) U
      let L := filt (fun x => !decide (x = a)) R
      have hU : Dist U := dist_nzs m (k m) Nat.le.refl
      have hR : Dist R := dist_filt _ hU
      have hLd : Dist L := dist_filt _ hR
      have aR : a ∈ R := by
        -- a is nonzero, hence in nzs: a = mk a.val, 1 ≤ a.val ≤ k m
        have hv : a.val ≠ 0 := fun e0 => ha (eq_zero_of_val (k m) e0)
        obtain ⟨j, hj⟩ : ∃ j, a.val = j + 1 := ⟨a.val - 1, (Nat.succ_pred_eq_of_pos (LibOrd.pos_of_ne_zero hv)).symm⟩
        have mem : ∀ n, j < n → n ≤ k m → mk (k m) (j + 1) ∈ nzs m n := by
          intro n
          induction n with
          | zero => intro h0; exact absurd h0 (Nat.not_lt_zero _)
          | succ n ih =>
            intro hjn hn
            cases Nat.lt_or_ge j n with
            | inl hlt => exact .tail _ (ih hlt (Nat.le_trans (Nat.le.step Nat.le.refl) hn))
            | inr hge => rw [Nat.le_antisymm (Nat.le_of_lt_succ hjn) hge]; exact .head _
        have : a = mk (k m) (j + 1) := by rw [← hj]; exact (mk_val (k m) a).symm
        rw [this]
        apply filt_mem
        · apply mem (k m) _ Nat.le.refl
          have := a.property; rw [hj] at this; exact Nat.lt_of_succ_lt_succ this
        · rw [← this, h]; rfl
      -- image: b³ ∈ L for every b ∈ U
      have hin : ∀ b, b ∈ U → cube b ∈ L := by
        intro b hb
        apply filt_mem
        · apply filt_mem
          · -- b³ ≠ 0, so it is in the list nzs of nonzero elements
            have hb0 : cube b ≠ K.zero := by
              intro e0
              have : pw K b 3 = K.zero := e0
              have hb0' := nz_of_mem m Nat.le.refl hb
              apply hb0'
              have h3 : K.mul (K.mul (K.mul K.one b) b) b = K.zero := this
              cases zp_noZD (k m) hp _ _ h3 with
              | inr h => exact h
              | inl h => cases zp_noZD (k m) hp _ _ h with
                | inr h => exact h
                | inl h => exact absurd h (by rw [show K.mul K.one b = b by lib_ring]; exact hb0')
            have hv : (cube b).val ≠ 0 := fun e0 => hb0 (eq_zero_of_val (k m) e0)
            obtain ⟨j, hj⟩ : ∃ j, (cube b).val = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (LibOrd.pos_of_ne_zero hv)).symm⟩
            have mem : ∀ n, j < n → n ≤ k m → mk (k m) (j + 1) ∈ nzs m n := by
              intro n
              induction n with
              | zero => intro h0; exact absurd h0 (Nat.not_lt_zero _)
              | succ n ih =>
                intro hjn hn
                cases Nat.lt_or_ge j n with
                | inl hlt => exact .tail _ (ih hlt (Nat.le_trans (Nat.le.step Nat.le.refl) hn))
                | inr hge => rw [Nat.le_antisymm (Nat.le_of_lt_succ hjn) hge]; exact .head _
            have e1 : cube b = mk (k m) (j + 1) := by rw [← hj]; exact (mk_val (k m) _).symm
            rw [e1]
            apply mem (k m) _ Nat.le.refl
            have := (cube b).property; rw [hj] at this; exact Nat.lt_of_succ_lt_succ this
          · -- (b³)^e = b^(3e) = 1
            show decide (pw K (pw K b 3) (e' + 1) = K.one) = true
            rw [← LibEuler.pw_mul_r, show 3 * (e' + 1) = k m from he.symm,
              LibFermat.fermat_unit (k m) hp b (nz_of_mem m Nat.le.refl hb)]; rfl
        · rw [decide_eq_false (hall b hb)]; rfl
      -- |U| = Σ_{c∈L} #fiber ≤ 3 |L|
      have hsum := fiber_sum cube U L hLd hin
      have hfib : ∀ c, c ∈ L → sum natS (fun b => indK natS (decide (cube b = c))) U ≤ 3 := by
        intro c hc
        rw [sum_ind_len (fun b => decide (cube b = c)) U]
        have hc0 : c ≠ K.zero := by
          intro e0
          have hcR := (mem_filt hc).1
          have h1 := of_decide_eq_true (mem_filt hcR).2
          rw [e0] at h1
          have z : pw K K.zero (e' + 1) = K.zero := by
            show K.mul (pw K K.zero e') K.zero = K.zero; lib_ring
          rw [z] at h1
          exact one_ne_zero' m h1.symm
        exact roots_xd m hp 2 c hc0 _ (dist_filt _ hU) (fun x hx => of_decide_eq_true (mem_filt hx).2)
      have hle : U.length ≤ 3 * L.length := by
        have h3 : sum natS (fun c => sum natS (fun b => indK natS (decide (cube b = c))) U) L ≤ sum natS (fun _ => 3) L :=
          sum_le natS LibSum.natLe _ _ L hfib
        have h4 : sum natS (fun _ => 3) L = L.length * 3 := LibGS.S_const 3 L
        rw [hsum]
        exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_of_eq (by lib_nat))
      -- |R| ≤ e, |L| + 1 = |R|
      have hRle : R.length ≤ e' + 1 :=
        roots_xd m hp e' K.one (one_ne_zero' m) R hR (fun x hx => of_decide_eq_true (mem_filt hx).2)
      have hLR : L.length + 1 = R.length := len_filt_ne a R (dist_cnt a R hR aR)
      have hUlen : U.length = 3 * (e' + 1) := by rw [len_nzs]; exact he
      have hL : L.length ≤ e' := Nat.le_of_succ_le_succ (show L.length + 1 ≤ e' + 1 by rw [hLR]; exact hRle)
      have h3L : 3 * L.length ≤ 3 * e' := by
        rw [show 3 * L.length = L.length + L.length + L.length by lib_nat, show 3 * e' = e' + e' + e' by lib_nat]
        exact LibSum.nat_add_le_add _ _ _ _ (LibSum.nat_add_le_add _ _ _ _ hL hL) hL
      have hbad : 3 * e' + 3 ≤ 3 * e' := by
        rw [show 3 * e' + 3 = 3 * (e' + 1) by lib_nat, ← hUlen]; exact Nat.le_trans hle h3L
      have : 3 * e' + 1 ≤ 3 * e' :=
        Nat.le_trans (show 3 * e' + 1 ≤ 3 * e' + 3 by
          rw [show 3 * e' + 3 = (3 * e' + 1) + 2 by lib_nat]; exact LibGcd.le_add' _ 2) hbad
      exact Nat.lt_irrefl _ this
  · intro ⟨b, hb⟩
    have hb0 : b ≠ K.zero := by
      intro e0; apply ha; rw [← hb, e0]; show K.mul (pw K K.zero 2) K.zero = K.zero; lib_ring
    rw [← hb, ← LibEuler.pw_mul_r, show 3 * (e' + 1) = k m from he.symm]
    exact LibFermat.fermat_unit (k m) hp b hb0

end LibCubicCrit

#print axioms LibCubicCrit.dist_cnt
#print axioms LibCubicCrit.fiber_sum
#print axioms LibCubicCrit.roots_xd
#print axioms LibCubicCrit.cubic_criterion

#print axioms LibCubicCrit.cnt_zero
#print axioms LibCubicCrit.sum_ind_len
#print axioms LibCubicCrit.len_eq_sum_one
#print axioms LibCubicCrit.one_ne_zero'
