/-
  ym/CloseCount — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-5a): the three closing links of the slice of a box
  meet a number of plaquettes and of time links which does not depend on the box.
  L are the sides, m + 1 the number of sites, the closing links have the numbers m, m + 1, m + 2 (ym/SliceTree).
    ct_one   a count over a nested list with at most one marked member
    ct_sts   a test which holds at one site at most is counted at most once over the sites
    lnk3     **at most 3 of the links of the list Lb are closing links**
    plq12    **at most 12 of the plaquettes of the list Pb contain a closing link**
  So the numbers in the condition hQ of ym/GoodTr and ym/BlockPick are at most 3 and 12 for every box.  Lean 4 core only, no axioms.
-/
import ym.SliceTree
import ym.MoveLocal
import ym.BlockMove
import ym.LinkGauge

namespace CloseCount

open MoveLocal (ct rp or_f)
open BlockMove (rk)
open BoxKer (Tr In up3 up3_in si sts3 pl3)
open TwistBox (rg rg_lt fm mem_fm)
open SliceTree (nu td nu_c nu_t nu_r dz dz_si si_m lt_ne pc Pb Lb)

/-! ## counting -/

section
variable {B : Type} (f : B → Bool)

theorem ct_app (l' : List B) : ∀ l : List B, ct f (l ++ l') = ct f l + ct f l'
  | [] => (Nat.zero_add _).symm
  | b :: l => by
    show cond (f b) (ct f (l ++ l') + 1) (ct f (l ++ l')) = cond (f b) (ct f l + 1) (ct f l) + ct f l'
    rw [ct_app l' l]
    cases f b with
    | true => exact (Nat.succ_add _ _).symm
    | false => rfl

theorem ct_len : ∀ l : List B, ct f l ≤ l.length
  | [] => Nat.le_refl 0
  | b :: l => by
    show cond (f b) (ct f l + 1) (ct f l) ≤ l.length + 1
    cases f b with
    | true => exact Nat.succ_le_succ (ct_len l)
    | false => exact Nat.le_trans (ct_len l) (Nat.le_succ _)

theorem ct_pos : ∀ l : List B, ct f l ≠ 0 → ∃ b, b ∈ l ∧ f b = true
  | [], h => absurd rfl h
  | b :: l, h => by
    cases e : f b with
    | true => exact ⟨b, List.Mem.head _, e⟩
    | false =>
      have h' : ct f l ≠ 0 := fun z => h (by
        show cond (f b) (ct f l + 1) (ct f l) = 0
        rw [e]
        exact z)
      obtain ⟨x, p, t⟩ := ct_pos l h'
      exact ⟨x, List.Mem.tail _ p, t⟩

theorem ct3 (x y w : B) (a : f x = false) (b : f y = false) (c : f w = false) : ct f [x, y, w] = 0 := by
  show cond (f x) (cond (f y) (cond (f w) (0 + 1) 0 + 1) (cond (f w) (0 + 1) 0) + 1) (cond (f y) (cond (f w) (0 + 1) 0 + 1) (cond (f w) (0 + 1) 0)) = 0
  rw [a, b, c]
  rfl

variable {A : Type} (g : A → List B)

theorem ct_fm0 : ∀ l : List A, (∀ a, a ∈ l → ct f (g a) = 0) → ct f (fm g l) = 0
  | [], _ => rfl
  | a :: l, h => by
    show ct f (g a ++ fm g l) = 0
    rw [ct_app, h a (List.Mem.head _), ct_fm0 l (fun x hx => h x (List.Mem.tail _ hx))]

/-- the count is at most c times the number of marked members -/
theorem ct_dom (T : A → Bool) (c : Nat) : ∀ l : List A, (∀ a, a ∈ l → ct f (g a) ≤ c) → (∀ a, a ∈ l → T a = false → ct f (g a) = 0) → ct f (fm g l) ≤ c * ct T l
  | [], _, _ => Nat.zero_le _
  | a :: l, hc, h0 => by
    have i := ct_dom T c l (fun x hx => hc x (List.Mem.tail _ hx)) (fun x hx => h0 x (List.Mem.tail _ hx))
    show ct f (g a ++ fm g l) ≤ c * cond (T a) (ct T l + 1) (ct T l)
    rw [ct_app]
    cases e : T a with
    | false =>
      rw [h0 a (List.Mem.head _) e, Nat.zero_add]
      exact i
    | true =>
      refine Nat.le_trans (Nat.add_le_add (hc a (List.Mem.head _)) i) (Nat.le_of_eq ?_)
      show c + c * ct T l = c * (ct T l + 1)
      generalize ct T l = x
      lib_nat
end

theorem ct_or {A : Type} (T T' : A → Bool) : ∀ l : List A, ct (fun a => T a || T' a) l ≤ ct T l + ct T' l
  | [] => Nat.le_refl 0
  | a :: l => by
    have i := ct_or T T' l
    show cond (T a || T' a) (ct (fun a => T a || T' a) l + 1) (ct (fun a => T a || T' a) l) ≤ cond (T a) (ct T l + 1) (ct T l) + cond (T' a) (ct T' l + 1) (ct T' l)
    cases T a with
    | false =>
      cases T' a with
      | false => exact i
      | true => exact Nat.succ_le_succ i
    | true =>
      cases T' a with
      | false => exact Nat.le_trans (Nat.succ_le_succ i) (Nat.le_of_eq (Nat.succ_add _ _).symm)
      | true => exact Nat.le_trans (Nat.succ_le_succ i) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _).symm) (Nat.le_succ _))

/-- **at most one marked member** -/
theorem ct_one {B : Type} (f : B → Bool) (g : Nat → List B) : ∀ n, (∀ a, a < n → ct f (g a) ≤ 1) →
    (∀ a a', a < n → a' < n → ct f (g a) ≠ 0 → ct f (g a') ≠ 0 → a = a') → ct f (fm g (rg n)) ≤ 1
  | 0, _, _ => Nat.zero_le 1
  | n + 1, h1, h2 => by
    show ct f (g n ++ fm g (rg n)) ≤ 1
    rw [ct_app]
    cases e : ct f (g n) with
    | zero =>
      rw [Nat.zero_add]
      exact ct_one f g n (fun a ha => h1 a (Nat.lt_succ_of_lt ha)) (fun a a' ha ha' => h2 a a' (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt ha'))
    | succ k =>
      have z : ct f (fm g (rg n)) = 0 := ct_fm0 f g _ (fun a ha => by
        cases e' : ct f (g a) with
        | zero => rfl
        | succ k' =>
          have q : a = n := h2 a n (Nat.lt_succ_of_lt (rg_lt n a ha)) (Nat.lt_succ_self n) (fun y => Nat.noConfusion (e'.symm.trans y)) (fun y => Nat.noConfusion (e.symm.trans y))
          have lt := rg_lt n a ha
          rw [q] at lt
          exact absurd lt (Nat.lt_irrefl n))
      have t := h1 n (Nat.lt_succ_self n)
      rw [e] at t
      rw [z]
      exact t

/-! ## the sites -/

theorem mem1 {A : Type} (x y : A) (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h' => nomatch h'

theorem mem3 (a b C : Nat) (z : Tr) (h : z ∈ fm (fun c => [((a, b, c) : Tr)]) (rg C)) : ∃ c, c < C ∧ z = (a, b, c) := by
  obtain ⟨c, hc, m⟩ := mem_fm _ _ _ h
  exact ⟨c, rg_lt _ _ hc, mem1 _ _ m⟩
theorem mem2 (a B C : Nat) (z : Tr) (h : z ∈ fm (fun b => fm (fun c => [((a, b, c) : Tr)]) (rg C)) (rg B)) : ∃ b c, b < B ∧ c < C ∧ z = (a, b, c) := by
  obtain ⟨b, hb, m⟩ := mem_fm _ _ _ h
  obtain ⟨c, hc, e⟩ := mem3 a b C z m
  exact ⟨b, c, rg_lt _ _ hb, hc, e⟩

/-- **a test which holds at one site at most** -/
theorem ct_sts (F : Tr → Bool) (L : Tr) (amo : ∀ z z', In L z → In L z' → F z = true → F z' = true → z = z') : ct F (sts3 L) ≤ 1 := by
  refine ct_one F (fun a => fm (fun b => fm (fun c => [((a, b, c) : Tr)]) (rg L.2.2)) (rg L.2.1)) L.1 (fun a ha => ?_) (fun a a' ha ha' n n' => ?_)
  · refine ct_one F (fun b => fm (fun c => [((a, b, c) : Tr)]) (rg L.2.2)) L.2.1 (fun b hb => ?_) (fun b b' hb hb' n n' => ?_)
    · refine ct_one F (fun c => [((a, b, c) : Tr)]) L.2.2 (fun c _ => ct_len F _) (fun c c' hc hc' n n' => ?_)
      obtain ⟨z, mz, tz⟩ := ct_pos F _ n
      obtain ⟨z', mz', tz'⟩ := ct_pos F _ n'
      rw [mem1 _ _ mz] at tz
      rw [mem1 _ _ mz'] at tz'
      exact congrArg (fun t : Tr => t.2.2) (amo _ _ ⟨ha, hb, hc⟩ ⟨ha, hb, hc'⟩ tz tz')
    · obtain ⟨z, mz, tz⟩ := ct_pos F _ n
      obtain ⟨z', mz', tz'⟩ := ct_pos F _ n'
      obtain ⟨c, hc, e⟩ := mem3 a b L.2.2 z mz
      obtain ⟨c', hc', e'⟩ := mem3 a b' L.2.2 z' mz'
      rw [e] at tz
      rw [e'] at tz'
      exact congrArg (fun t : Tr => t.2.1) (amo _ _ ⟨ha, hb, hc⟩ ⟨ha, hb', hc'⟩ tz tz')
  · obtain ⟨z, mz, tz⟩ := ct_pos F _ n
    obtain ⟨z', mz', tz'⟩ := ct_pos F _ n'
    obtain ⟨b, c, hb, hc, e⟩ := mem2 a L.2.1 L.2.2 z mz
    obtain ⟨b', c', hb', hc', e'⟩ := mem2 a' L.2.1 L.2.2 z' mz'
    rw [e] at tz
    rw [e'] at tz'
    exact congrArg (fun t : Tr => t.1) (amo _ _ ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩ tz tz')

theorem up_inj (L z z' : Tr) : ∀ a, up3 L z a = up3 L z' a → z = z'
  | 0, e => by
    have e1 := congrArg (fun t : Tr => t.1) e
    have e2 := congrArg (fun t : Tr => t.2.1) e
    have e3 := congrArg (fun t : Tr => t.2.2) e
    exact Prod.ext (LinkGauge.inc_inj _ _ _ e1) (Prod.ext e2 e3)
  | 1, e => by
    have e1 := congrArg (fun t : Tr => t.1) e
    have e2 := congrArg (fun t : Tr => t.2.1) e
    have e3 := congrArg (fun t : Tr => t.2.2) e
    exact Prod.ext e1 (Prod.ext (LinkGauge.inc_inj _ _ _ e2) e3)
  | _ + 2, e => by
    have e1 := congrArg (fun t : Tr => t.1) e
    have e2 := congrArg (fun t : Tr => t.2.1) e
    have e3 := congrArg (fun t : Tr => t.2.2) e
    exact Prod.ext e1 (Prod.ext e2 (LinkGauge.inc_inj _ _ _ e3))

/-! ## the closing links -/

theorem rk_lo : ∀ m j l, l < m → rk m j l = false
  | 0, _, l, h => absurd h (Nat.not_lt_zero l)
  | _ + 1, _, 0, _ => rfl
  | m + 1, j, l + 1, h => rk_lo m j l (Nat.lt_of_succ_lt_succ h)
theorem rk0_hi : ∀ j i, rk 0 j (j + i) = false
  | 0, i => by
    rw [Nat.zero_add]
    cases i <;> rfl
  | j + 1, i => by
    rw [Nat.succ_add]
    exact rk0_hi j i
theorem rk_hi : ∀ m j i, rk m j (m + j + i) = false
  | 0, j, i => by
    rw [Nat.zero_add]
    exact rk0_hi j i
  | m + 1, j, i => by
    rw [Nat.succ_add, Nat.succ_add]
    exact rk_hi m j i
theorem rk_at : ∀ m j, rk m (j + 1) m = true
  | 0, _ => rfl
  | m + 1, j => rk_at m j

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1)

include hV in
/-- the links of the other sites are not closing links -/
theorem nr_f (z : Tr) (h : In L z) (n : si L z ≠ m) (μ : Nat) : rk m 3 (nu L m z μ) = false := by
  cases Nat.decEq μ (td L z) with
  | isTrue e =>
    rw [nu_t L m z μ n e]
    exact rk_lo m 3 _ (lt_ne _ _ (si_m L m hV z h) n)
  | isFalse e =>
    rw [nu_r L m z μ n e]
    exact rk_hi m 3 _

theorem not_root (w : Tr) (f : rk m 3 (nu L m w 0) = false) : si L w ≠ m := fun e => by
  rw [nu_c L m w 0 e] at f
  exact Bool.noConfusion ((rk_at m 2).symm.trans f)

include hV in
theorem root_of (w : Tr) (hw : In L w) (t : rk m 3 (nu L m w 0) = true) : si L w = m := by
  cases Nat.decEq (si L w) m with
  | isTrue e => exact e
  | isFalse n => exact Bool.noConfusion ((nr_f L m hV w hw n 0).symm.trans t)

include hV in
/-- the test of the last site, after a map of the sites which is one to one -/
theorem amo (σ : Tr → Tr) (hσ : ∀ z, In L z → In L (σ z)) (inj : ∀ z z', σ z = σ z' → z = z') (z z' : Tr) (hz : In L z) (hz' : In L z')
    (t : rk m 3 (nu L m (σ z) 0) = true) (t' : rk m 3 (nu L m (σ z') 0) = true) : z = z' :=
  inj z z' ((dz_si L (σ z) (hσ z hz)).symm.trans ((congrArg (dz L) ((root_of L m hV _ (hσ z hz) t).trans (root_of L m hV _ (hσ z' hz') t').symm)).trans (dz_si L (σ z') (hσ z' hz'))))

include hV in
theorem one0 : ct (fun z => rk m 3 (nu L m z 0)) (sts3 L) ≤ 1 :=
  ct_sts _ L (amo L m hV (fun z => z) (fun _ h => h) (fun _ _ e => e))
include hV in
theorem one_up (a : Nat) : ct (fun z => rk m 3 (nu L m (up3 L z a) 0)) (sts3 L) ≤ 1 :=
  ct_sts _ L (amo L m hV (fun z => up3 L z a) (fun z h => up3_in L z h a) (fun z z' e => up_inj L z z' a e))

include hV in
/-- **the closing links among the links** -/
theorem lnk3 : ct (rk m 3) (Lb L m) ≤ 3 := by
  have d := ct_dom (rk m 3) (fun z => fm (fun μ => [nu L m z μ]) (rg 3)) (fun z => rk m 3 (nu L m z 0)) 3 (sts3 L)
    (fun z _ => ct_len (rk m 3) [nu L m z 2, nu L m z 1, nu L m z 0])
    (fun z hz f => by
      have n := not_root L m z f
      have i := BoxKer.sts3_in L z hz
      exact ct3 (rk m 3) _ _ _ (nr_f L m hV z i n 2) (nr_f L m hV z i n 1) (nr_f L m hV z i n 0))
  exact Nat.le_trans d (Nat.mul_le_mul (Nat.le_refl 3) (one0 L m hV))

include hV in
/-- **the plaquettes with a closing link** -/
theorem plq12 : ct (rp (rk m 3)) (Pb L m) ≤ 12 := by
  have d := ct_dom (rp (rk m 3)) (fun z => fm (fun p => [pc L m z p]) pl3)
    (fun z => rk m 3 (nu L m z 0) || (rk m 3 (nu L m (up3 L z 0) 0) || (rk m 3 (nu L m (up3 L z 1) 0) || rk m 3 (nu L m (up3 L z 2) 0)))) 3 (sts3 L)
    (fun z _ => ct_len (rp (rk m 3)) [pc L m z (0, 1), pc L m z (0, 2), pc L m z (1, 2)])
    (fun z hz f => by
      have i := BoxKer.sts3_in L z hz
      obtain ⟨f0, f'⟩ := or_f _ _ f
      obtain ⟨f1, f''⟩ := or_f _ _ f'
      obtain ⟨f2, f3⟩ := or_f _ _ f''
      have A := nr_f L m hV z i (not_root L m z f0)
      have A0 := nr_f L m hV _ (up3_in L z i 0) (not_root L m _ f1)
      have A1 := nr_f L m hV _ (up3_in L z i 1) (not_root L m _ f2)
      have A2 := nr_f L m hV _ (up3_in L z i 2) (not_root L m _ f3)
      have r : ∀ (p : Nat × Nat × Nat × Nat), rk m 3 p.1 = false → rk m 3 p.2.1 = false → rk m 3 p.2.2.1 = false → rk m 3 p.2.2.2 = false → rp (rk m 3) p = false := fun p h1 h2 h3 h4 => by
        unfold MoveLocal.rp
        rw [h1, h2, h3, h4]
        rfl
      exact ct3 (rp (rk m 3)) _ _ _ (r (pc L m z (0, 1)) (A 0) (A0 1) (A1 0) (A 1)) (r (pc L m z (0, 2)) (A 0) (A0 2) (A2 0) (A 2)) (r (pc L m z (1, 2)) (A 1) (A1 2) (A2 1) (A 2)))
  have h4 : ct (fun z => rk m 3 (nu L m z 0) || (rk m 3 (nu L m (up3 L z 0) 0) || (rk m 3 (nu L m (up3 L z 1) 0) || rk m 3 (nu L m (up3 L z 2) 0)))) (sts3 L) ≤ 1 + (1 + (1 + 1)) :=
    Nat.le_trans (ct_or _ _ _) (Nat.add_le_add (one0 L m hV) (Nat.le_trans (ct_or _ _ _) (Nat.add_le_add (one_up L m hV 0) (Nat.le_trans (ct_or _ _ _) (Nat.add_le_add (one_up L m hV 1) (one_up L m hV 2))))))
  have r : 3 * ct (fun z => rk m 3 (nu L m z 0) || (rk m 3 (nu L m (up3 L z 0) 0) || (rk m 3 (nu L m (up3 L z 1) 0) || rk m 3 (nu L m (up3 L z 2) 0)))) (sts3 L) ≤ 3 * (1 + (1 + (1 + 1))) := Nat.mul_le_mul (Nat.le_refl 3) h4
  exact Nat.le_trans d r
end

end CloseCount

#print axioms CloseCount.ct_sts
#print axioms CloseCount.lnk3
#print axioms CloseCount.plq12
