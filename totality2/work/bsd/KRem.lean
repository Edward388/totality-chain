/-
  bsd/KRem.lean — BSD goal T39F-E1c-0 (third piece): remainders modulo a monic g (length n + 1, coefficient 1 at
  n) are unique. Each step of pmodAux cancels the top coefficient (step_top), so with the fuel a.length + 1 the
  result has length < g.length and is normalized (pmod_spec); two normalized remainders that are congruent modulo
  g are equal, because a nonzero multiple h·g has a nonzero coefficient at degree ≥ n (cong_zero, pmul_top). Hence
  pmod g depends only on the class modulo g (pmod_eq) and is idempotent (pmod_idem): ℚ[t]/(g) has canonical
  representatives.
    le_ex, coef_ge, coef_last, sub_self_add, sub_add', coef_pshift_hi, step_top, len_le_of_van, pnorm_len_le,
    pmodAux_spec, pmod_spec, cong_zero, rem_unique, pmod_eq, pmod_idem
  Lean 4 core plus bsd/KRed.
-/
import bsd.KRed

namespace KRem
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed

theorem le_ex {a : Nat} {b : Nat} (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro k e => exact ⟨k + 1, by rw [e]; rfl⟩

theorem coef_ge : ∀ (l : QP) (j : Nat), l.length ≤ j → coef l j = zeroQ
  | [], j, _ => coef_nil j
  | _ :: _, 0, h => (Nat.not_succ_le_zero _ h).elim
  | _ :: l, j + 1, h => coef_ge l j (Nat.le_of_succ_le_succ h)

theorem coef_last : ∀ (a : Q) (l : QP), lastD (a :: l) zeroQ = coef (a :: l) l.length
  | _, [] => rfl
  | _, b :: l => coef_last b l

theorem sub_self_add : ∀ n d : Nat, (n + d) - n = d
  | 0, d => Nat.zero_add d
  | n + 1, d => by
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact sub_self_add n d

theorem sub_add' (n d : Nat) : (n + d + 1) - (n + 1) = d := by
  rw [Nat.succ_sub_succ_eq_sub]
  exact sub_self_add n d

theorem coef_pshift_hi (g : QP) : ∀ (k j : Nat), coef (pshift k g) (j + k) = coef g j
  | 0, _ => rfl
  | k + 1, j => coef_pshift_hi g k j

theorem qa (c : Q) : addQ c (mulQ (negQ c) oneQ) = zeroQ := by
  show ratR.add c (ratR.mul (ratR.neg c) ratR.one) = ratR.zero
  lib_ring

theorem qb (c : Q) : addQ zeroQ (mulQ c zeroQ) = zeroQ := by
  show ratR.add ratR.zero (ratR.mul c ratR.zero) = ratR.zero
  lib_ring

/-- **One step cancels the top coefficient.** -/
theorem step_top (g a : QP) (n L : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (ha : a.length = L + 1)
    (hnL : n ≤ L) :
    ∀ i, coef (padd a (pscale (negQ (lastD a zeroQ)) (pshift (a.length - g.length) g))) (i + L) = zeroQ := by
  obtain ⟨d, hd⟩ := le_ex hnL
  have hk : a.length - g.length = d := by rw [ha, hg, hd]; exact sub_add' n d
  have hc : lastD a zeroQ = coef a L := by
    cases a with
    | nil => exact Nat.noConfusion ha
    | cons x l =>
      have hl : l.length = L := Nat.succ.inj ha
      rw [coef_last, hl]
  intro i
  rw [hk, coef_padd, coef_pscale, hc]
  cases i with
  | zero =>
    rw [Nat.zero_add]
    have e : coef (pshift d g) L = coef g n := by rw [hd]; exact coef_pshift_hi g d n
    rw [e, hg1]
    exact qa _
  | succ i =>
    have e1 : coef a (i + 1 + L) = zeroQ := coef_ge a _ (by
      rw [ha, Nat.add_comm (i + 1) L]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) L)
    have e2 : coef (pshift d g) (i + 1 + L) = zeroQ := by
      rw [hd, ← Nat.add_assoc, coef_pshift_hi g d (i + 1 + n)]
      exact coef_ge g _ (by
        rw [hg, Nat.add_comm (i + 1) n]
        exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) n)
    rw [e1, e2]
    exact qb _

/-- Vanishing from degree m on bounds the normalized length by m. -/
theorem len_le_of_van (x : QP) (m : Nat) (h : ∀ i, coef x (i + m) = zeroQ) : (pnorm x).length ≤ m := by
  cases hL : (pnorm x).length with
  | zero => exact Nat.zero_le m
  | succ L =>
    cases Nat.lt_or_ge L m with
    | inl hl => exact hl
    | inr hge =>
      obtain ⟨e, he⟩ := le_ex hge
      have t := (top_of_len x L hL).1
      have z : coef x L = zeroQ := by rw [he, Nat.add_comm]; exact h e
      exact (t (num_eq_zero_of _ z)).elim

theorem pnorm_len_le : ∀ a : QP, (pnorm a).length ≤ a.length
  | [] => Nat.le_refl 0
  | x :: p => by
    rw [pnorm_cons]
    have ih := pnorm_len_le p
    generalize pnorm p = q at ih
    cases q with
    | nil =>
      cases hx : isZeroQ x with
      | true => rw [pcons_nil_t x hx]; exact Nat.zero_le _
      | false => rw [pcons_nil_f x hx]; exact Nat.succ_le_succ (Nat.zero_le _)
    | cons y q => exact Nat.succ_le_succ ih

theorem pnorm_idem (a : QP) : pnorm (pnorm a) = pnorm a := canon_eq (pnorm a) a (coef_pnorm a)

/-- **The remainder is short and normalized.** -/
theorem pmodAux_spec (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) :
    ∀ (f : Nat) (a : QP), (pnorm a).length < f + g.length →
      (pmodAux g f a).length < g.length ∧ pnorm (pmodAux g f a) = pmodAux g f a
  | 0, a, h => ⟨by rw [Nat.zero_add] at h; exact h, pnorm_idem a⟩
  | f + 1, a, h => by
    show (if (pnorm a).length < g.length then pnorm a
      else pmodAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ))
        (pshift ((pnorm a).length - g.length) g)))).length < g.length ∧
      pnorm (if (pnorm a).length < g.length then pnorm a
      else pmodAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ))
        (pshift ((pnorm a).length - g.length) g)))) =
      (if (pnorm a).length < g.length then pnorm a
      else pmodAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ))
        (pshift ((pnorm a).length - g.length) g))))
    cases Nat.lt_or_ge (pnorm a).length g.length with
    | inl hl =>
      rw [ite_eq_left hl]
      exact ⟨hl, pnorm_idem a⟩
    | inr hge =>
      rw [ite_eq_right (fun hl => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl hge))]
      apply pmodAux_spec g n hg hg1 f
      have ex : ∃ L, (pnorm a).length = L + 1 := by
        cases h' : (pnorm a).length with
        | zero =>
          rw [h', hg] at hge
          exact (Nat.not_succ_le_zero n hge).elim
        | succ L => exact ⟨L, rfl⟩
      obtain ⟨L, hL⟩ := ex
      have hnL : n ≤ L := by rw [hL, hg] at hge; exact Nat.le_of_succ_le_succ hge
      have v := step_top g (pnorm a) n L hg hg1 hL hnL
      have b1 := len_le_of_van _ L v
      have b2 : L < f + g.length := by
        rw [hL, Nat.add_right_comm f 1 g.length] at h
        exact Nat.lt_of_succ_lt_succ h
      exact Nat.lt_of_le_of_lt b1 b2

theorem pmod_spec (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (a : QP) :
    (pmod g a).length < g.length ∧ pnorm (pmod g a) = pmod g a :=
  pmodAux_spec g n hg hg1 (a.length + 1) a
    (Nat.lt_of_le_of_lt (pnorm_len_le a) (Nat.lt_of_lt_of_le (Nat.lt_succ_self a.length) (Nat.le_add_right _ _)))

/-! ## Uniqueness of remainders -/

theorem van_g (g : QP) (n : Nat) (hg : g.length = n + 1) : Van g n := fun i =>
  coef_ge g _ (by rw [hg]; exact Nat.le_add_left (n + 1) i)

theorem mul_oneQ' (x : Q) : mulQ x oneQ = x := by
  show ratR.mul x ratR.one = x
  lib_ring

/-- A multiple h·g of degree < n is zero. -/
theorem cong_zero (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (r h : QP)
    (hr : (pnorm r).length ≤ n) (e : CEq r (pmul h g)) : ∀ k, coef h k = zeroQ := by
  cases hL : (pnorm h).length with
  | zero =>
    intro k
    have hn : pnorm h = [] := by
      cases hp : pnorm h with
      | nil => rfl
      | cons y q => rw [hp] at hL; exact Nat.noConfusion hL
    rw [← coef_pnorm h k, hn, coef_nil]
  | succ m =>
    have t := top_of_len h m hL
    have p := (pmul_top g n (van_g g n hg) h m t.2).1
    rw [hg1, mul_oneQ'] at p
    have z : coef r (n + m) = zeroQ := by
      rw [← coef_pnorm r]
      exact coef_ge _ _ (Nat.le_trans hr (Nat.le_add_right n m))
    rw [e (n + m), p] at z
    exact (t.1 (num_eq_zero_of _ z)).elim

theorem qc (x y z : Q) (h : x = addQ y z) (hz : z = zeroQ) : x = y := by
  rw [h, hz, add_zeroQ]

theorem qd (x y z : Q) (h : x = addQ y z) : addQ x (mulQ mone y) = z := by
  rw [h]
  show ratR.add (ratR.add y z) (ratR.mul (ratR.neg ratR.one) y) = z
  lib_ring

/-- **Congruent normalized remainders are equal.** -/
theorem rem_unique (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (r1 r2 : QP)
    (n1 : pnorm r1 = r1) (n2 : pnorm r2 = r2) (l1 : r1.length < g.length) (l2 : r2.length < g.length)
    (h : Cong g r1 r2) : r1 = r2 := by
  obtain ⟨u, hu⟩ := h
  have l1' : r1.length ≤ n := by rw [hg] at l1; exact Nat.le_of_lt_succ l1
  have l2' : r2.length ≤ n := by rw [hg] at l2; exact Nat.le_of_lt_succ l2
  have e : CEq (padd r1 (pscale mone r2)) (pmul u g) := fun k => by
    rw [coef_padd, coef_pscale]
    have hk := hu k
    rw [coef_padd] at hk
    exact qd _ _ _ hk
  have hr : (pnorm (padd r1 (pscale mone r2))).length ≤ n := len_le_of_van _ n (fun i => by
    rw [coef_padd, coef_pscale, coef_ge r1 _ (Nat.le_trans l1' (Nat.le_add_left n i)),
      coef_ge r2 _ (Nat.le_trans l2' (Nat.le_add_left n i))]
    exact qb _)
  have hz := cong_zero g n hg hg1 _ u hr e
  have c : CEq r1 r2 := fun k => by
    have hk := hu k
    rw [coef_padd] at hk
    exact qc _ _ _ hk (pmul_zeroL g u hz k)
  rw [← n1, ← n2]
  exact canon_eq r1 r2 c

/-- **pmod g depends only on the class modulo g.** -/
theorem pmod_eq (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) {a b : QP}
    (h : Cong g a b) : pmod g a = pmod g b :=
  rem_unique g n hg hg1 _ _ (pmod_spec g n hg hg1 a).2 (pmod_spec g n hg hg1 b).2 (pmod_spec g n hg hg1 a).1
    (pmod_spec g n hg hg1 b).1 (cong_trans g (cong_symm g (pmod_cong g a)) (cong_trans g h (pmod_cong g b)))

/-- **Reduction is idempotent: pmod g a is a canonical element of ℚ[t]/(g).** -/
theorem pmod_idem (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (a : QP) :
    pmod g (pmod g a) = pmod g a :=
  pmod_eq g n hg hg1 (cong_symm g (pmod_cong g a))

end KRem

#print axioms KRem.le_ex
#print axioms KRem.coef_ge
#print axioms KRem.coef_last
#print axioms KRem.sub_self_add
#print axioms KRem.sub_add'
#print axioms KRem.coef_pshift_hi
#print axioms KRem.step_top
#print axioms KRem.len_le_of_van
#print axioms KRem.pnorm_len_le
#print axioms KRem.pnorm_idem
#print axioms KRem.pmodAux_spec
#print axioms KRem.pmod_spec
#print axioms KRem.cong_zero
#print axioms KRem.rem_unique
#print axioms KRem.pmod_eq
#print axioms KRem.pmod_idem
