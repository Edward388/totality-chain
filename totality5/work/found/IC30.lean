/-
  T153 ((infinity,1)-categories), part 30. found/IC30 — function complexes,
  I: the horn Lambda^(n+2)_k x K inside Delta^(n+2) x K as a subcomplex, a
  horn of Fun(K, X) glued into a partial map on it (canonical values, unique
  by the horn compatibilities), and the retraction
    r : Delta^2 x Delta^(n+2) -> Delta^(n+2),  r(0,y) = min(y,k), r(1,y) = k,
    r(2,y) = max(y,k),
  of s(y) = (0,y) (y<k), (1,k), (2,y) (y>k), which maps
  Lambda^2_1 x Delta^(n+2) ∪ Delta^2 x Lambda^(n+2)_k into Lambda^(n+2)_k.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC29

namespace Found

namespace IC

open Simp

universe w

/-! ## min -/

def mn2 (x y : Nat) : Nat := cond (gtb x y) y x

theorem mn2_le {x y : Nat} (h : x ≤ y) : mn2 x y = x := congrArg (fun t => cond t y x) (le_gtb x y h)
theorem mn2_gt {x y : Nat} (h : y < x) : mn2 x y = y := congrArg (fun t => cond t y x) (lt_gtb x y h)

theorem mn2_le_l (x y : Nat) : mn2 x y ≤ x :=
  match Nat.lt_or_ge y x with
  | .inl h => by rw [mn2_gt h]; exact Nat.le_of_lt h
  | .inr h => by rw [mn2_le h]; exact Nat.le_refl x

theorem mn2_le_r (x y : Nat) : mn2 x y ≤ y :=
  match Nat.lt_or_ge y x with
  | .inl h => by rw [mn2_gt h]; exact Nat.le_refl y
  | .inr h => by rw [mn2_le h]; exact h

theorem le_mn2 {x y t : Nat} (hx : t ≤ x) (hy : t ≤ y) : t ≤ mn2 x y :=
  match Nat.lt_or_ge y x with
  | .inl h => by rw [mn2_gt h]; exact hy
  | .inr h => by rw [mn2_le h]; exact hx

theorem mn2_cases (x y : Nat) : mn2 x y = x ∨ mn2 x y = y :=
  match Nat.lt_or_ge y x with
  | .inl h => .inr (mn2_gt h)
  | .inr h => .inl (mn2_le h)

theorem mx2_cases (x y : Nat) : mx2 x y = x ∨ mx2 x y = y :=
  match Nat.lt_or_ge y x with
  | .inl h => .inl (mx2_gt h)
  | .inr h => .inr (mx2_ge h)

theorem mx2_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : mx2 x y ≤ mx2 x' y' :=
  mx2_le (Nat.le_trans hx (le_mx2_l _ _)) (Nat.le_trans hy (le_mx2_r _ _))

theorem mn2_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : mn2 x y ≤ mn2 x' y' :=
  le_mn2 (Nat.le_trans (mn2_le_l _ _) hx) (Nat.le_trans (mn2_le_r _ _) hy)

/-! ## the retraction -/

section retr

variable {N k : Nat} (hkN : k ≤ N)

def loR (k x : Nat) : Nat := cond (gtb 1 x) 0 k
def hiR (N k x : Nat) : Nat := cond (gtb 2 x) k N

theorem lo_0 (k : Nat) : loR k 0 = 0 := rfl
theorem lo_pos {x : Nat} (h : 1 ≤ x) : loR k x = k := congrArg (fun t => cond t 0 k) (le_gtb 1 x h)
theorem hi_lo {x : Nat} (h : x ≤ 1) : hiR N k x = k := congrArg (fun t => cond t k N) (lt_gtb 2 x (Nat.lt_succ_of_le h))
theorem hi_2 {x : Nat} (h : 2 ≤ x) : hiR N k x = N := congrArg (fun t => cond t k N) (le_gtb 2 x h)

theorem lo_mono {x x' : Nat} (h : x ≤ x') : loR k x ≤ loR k x' :=
  match Nat.lt_or_ge x 1 with
  | .inl h0 => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0), lo_0]; exact Nat.zero_le _
  | .inr h1 => by rw [lo_pos h1, lo_pos (Nat.le_trans h1 h)]; exact Nat.le_refl k

include hkN in
theorem k_le_hi (x : Nat) : k ≤ hiR N k x :=
  match Nat.lt_or_ge x 2 with
  | .inl h => by rw [hi_lo (Nat.le_of_lt_succ h)]; exact Nat.le_refl k
  | .inr h => by rw [hi_2 h]; exact hkN

include hkN in
theorem hi_le (x : Nat) : hiR N k x ≤ N :=
  match Nat.lt_or_ge x 2 with
  | .inl h => by rw [hi_lo (Nat.le_of_lt_succ h)]; exact hkN
  | .inr h => by rw [hi_2 h]; exact Nat.le_refl N

include hkN in
theorem hi_mono {x x' : Nat} (h : x ≤ x') : hiR N k x ≤ hiR N k x' :=
  match Nat.lt_or_ge x' 2 with
  | .inl h' => by
    rw [hi_lo (Nat.le_of_lt_succ h'), hi_lo (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt h h'))]; exact Nat.le_refl k
  | .inr h' => by rw [hi_2 h']; exact hi_le hkN x

/-- r(x, y) = min(max(y, lo x), hi x) -/
def Rf (N k x y : Nat) : Nat := mn2 (mx2 y (loR k x)) (hiR N k x)

include hkN in
theorem Rf_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : Rf N k x y ≤ Rf N k x' y' :=
  mn2_mono (mx2_mono hy (lo_mono hx)) (hi_mono hkN hx)

include hkN in
theorem Rf_le (x y : Nat) : Rf N k x y ≤ N := Nat.le_trans (mn2_le_r _ _) (hi_le hkN x)

include hkN in
theorem Rf_ge_k {x : Nat} (y : Nat) (h : 1 ≤ x) : k ≤ Rf N k x y :=
  le_mn2 (by rw [lo_pos h]; exact le_mx2_r _ _) (k_le_hi hkN x)

theorem Rf_le_k {x : Nat} (y : Nat) (h : x ≤ 1) : Rf N k x y ≤ k := by
  show mn2 (mx2 y (loR k x)) (hiR N k x) ≤ k
  rw [hi_lo h]; exact mn2_le_r _ _

include hkN in
theorem Rf_cases (x : Nat) {y : Nat} (hy : y ≤ N) : Rf N k x y = y ∨ Rf N k x y = k :=
  have hm : mx2 y (loR k x) = y ∨ mx2 y (loR k x) = k :=
    match mx2_cases y (loR k x), Nat.lt_or_ge x 1 with
    | .inl e, _ => .inl e
    | .inr e, .inr h1 => .inr (e.trans (lo_pos h1))
    | .inr e, .inl h0 => .inl (Nat.le_antisymm (by
        rw [e, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)]
        exact Nat.zero_le y) (le_mx2_l _ _))
  have hc : mx2 y (loR k x) ≤ N := hm.elim (fun e => by rw [e]; exact hy) (fun e => by rw [e]; exact hkN)
  match mn2_cases (mx2 y (loR k x)) (hiR N k x), Nat.lt_or_ge x 2 with
  | .inl e, _ => hm.elim (fun e' => .inl (e.trans e')) (fun e' => .inr (e.trans e'))
  | .inr e, .inl h => .inr (e.trans (hi_lo (Nat.le_of_lt_succ h)))
  | .inr e, .inr h =>
    have e2 : mn2 (mx2 y (loR k x)) (hiR N k x) = mx2 y (loR k x) :=
      Nat.le_antisymm (mn2_le_l _ _) (Nat.le_trans hc (Nat.le_of_eq (e.trans (hi_2 h)).symm))
    hm.elim (fun e' => .inl (e2.trans e')) (fun e' => .inr (e2.trans e'))

/-- r ∘ s = id -/
theorem rs_id {k' y : Nat} (hy : y ≤ N) : Rf N (k' + 1) (uW k' k' y) y = y :=
  match Nat.lt_or_ge k' y with
  | .inr h => by
    show mn2 (mx2 y (loR (k' + 1) (uW k' k' y))) (hiR N (k' + 1) (uW k' k' y)) = y
    rw [uW_0 (Nat.le_refl k') h, lo_0, hi_lo (Nat.zero_le 1)]
    have e : mx2 y 0 = y := match mx2_cases y 0 with
      | .inl e => e
      | .inr e => e.trans (Nat.eq_zero_of_le_zero (Nat.le_trans (le_mx2_l y 0) (Nat.le_of_eq e))).symm
    rw [e, mn2_le (Nat.le_succ_of_le h)]
  | .inl h => match Nat.lt_or_ge (k' + 1) y with
    | .inr h' => by
      have e : y = k' + 1 := Nat.le_antisymm h' h
      subst e
      show mn2 (mx2 (k' + 1) (loR (k' + 1) (uW k' k' (k' + 1)))) (hiR N (k' + 1) (uW k' k' (k' + 1))) = k' + 1
      rw [uW_1 (Nat.le_refl k') (Nat.le_refl k'), lo_pos (Nat.le_refl 1), hi_lo (Nat.le_refl 1)]
      have e1 : mx2 (k' + 1) (k' + 1) = k' + 1 := (mx2_cases _ _).elim id id
      rw [e1, mn2_le (Nat.le_refl _)]
    | .inl h' => by
      show mn2 (mx2 y (loR (k' + 1) (uW k' k' y))) (hiR N (k' + 1) (uW k' k' y)) = y
      rw [uW_2 (Nat.le_refl k') h', lo_pos (Nat.le_succ 1), hi_2 (Nat.le_refl 2), mx2_gt h', mn2_le hy]

end retr

/-- the map r on simplices -/
def rD {q N : Nat} (k : Nat) (hkN : k ≤ N) (u : DHom q 2) (α : DHom q N) : DHom q N :=
  ⟨fun t => Rf N k (u.f t) (α.f t), fun t ht => Rf_mono hkN (u.mono t ht) (α.mono t ht),
    fun _ _ => Rf_le hkN _ _⟩

/-! ## horns of Fun(K, X) as partial maps -/

section hornglue

variable (Kw : ClW.{w}) {K X : SSet.{w}} {n k : Nat} (h : Horn (FunS K X) n k)

/-- Lambda^(n+2)_k x K -/
def AH (K : SSet.{w}) (n k : Nat) : Sub (SProd (Simp.{w} (n + 2)) K) where
  P q z := ∃ i, i ≤ n + 2 ∧ i ≠ k ∧ ∀ r, r ≤ q → z.1.down.f r ≠ i
  P_eqv _ {_ _} e hz := match hz with
    | ⟨i, hi, hik, hm⟩ => ⟨i, hi, hik, fun r hr e' => hm r hr ((e.1 r hr).trans e')⟩
  P_map g _ hz := match hz with
    | ⟨i, hi, hik, hm⟩ => ⟨i, hi, hik, fun r hr => hm _ (g.bound r hr)⟩

/-- canonical values of the horn -/
def CanH {q : Nat} (z : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car) (x : (X.obj (q : Nat)).car) : Prop :=
  ∃ (i : Nat) (a : DHom q (n + 1)), i ≤ n + 2 ∧ i ≠ k ∧ (∀ r, r ≤ q → z.1.down.f r = sk i (a.f r)) ∧
    (X.obj (q : Nat)).eqv x ((h.x i).app q (⟨a⟩, z.2))

theorem canH_two {q : Nat} (κ : (K.obj (q : Nat)).car) (a a' : DHom q (n + 1)) {i J : Nat} (hiJ : i < J + 1)
    (hJ : J + 1 ≤ n + 2) (hik : i ≠ k) (hJk : J + 1 ≠ k) (hw : ∀ r, r ≤ q → sk i (a.f r) = sk (J + 1) (a'.f r)) :
    (X.obj (q : Nat)).eqv ((h.x i).app q (⟨a⟩, κ)) ((h.x (J + 1)).app q (⟨a'⟩, κ)) :=
  have hiJ' : i ≤ J := Nat.le_of_lt_succ hiJ
  have hJ' : J ≤ n + 1 := Nat.le_of_succ_le_succ hJ
  have hi : i ≤ n + 1 := Nat.le_trans hiJ' hJ'
  have hmiss : ∀ r, r ≤ q → a'.f r ≠ i := fun r hr e => sk_ne i (a.f r) (by
    rw [hw r hr, e, sk_lt (Nat.lt_succ_of_le hiJ')])
  have ht := unsk_spec a' hi hmiss
  let t := unsk a' i hi
  have hwt : ∀ r, r ≤ q → a.f r = sk J (t.f r) := fun r hr =>
    sk_inj ((hw r hr).trans (by rw [ht r hr]; exact sk_sk hiJ' _))
  have m1 : (X.obj (q : Nat)).eqv ((h.x i).app q (⟨a⟩, κ)) ((h.x i).app q (⟨dComp t (face n J)⟩, κ)) :=
    (h.x i).app_eqv q (x := (⟨a⟩, κ)) (y := (⟨dComp t (face n J)⟩, κ)) ⟨hwt, (K.obj _).refl _⟩
  have m2 : (X.obj (q : Nat)).eqv ((h.x i).app q (⟨dComp t (face n J)⟩, κ))
      ((h.x (J + 1)).app q (⟨dComp t (face n i)⟩, κ)) :=
    (X.obj _).symm (h.compat i J hiJ' hJ' hik hJk q (⟨t⟩, κ))
  have m3 : (X.obj (q : Nat)).eqv ((h.x (J + 1)).app q (⟨dComp t (face n i)⟩, κ)) ((h.x (J + 1)).app q (⟨a'⟩, κ)) :=
    (h.x (J + 1)).app_eqv q (x := (⟨dComp t (face n i)⟩, κ)) (y := (⟨a'⟩, κ))
      ⟨fun r hr => (ht r hr).symm, (K.obj _).refl _⟩
  (X.obj _).trans m1 ((X.obj _).trans m2 m3)

theorem canH_lt {q : Nat} (κ : (K.obj (q : Nat)).car) (a a' : DHom q (n + 1)) {i i' : Nat} (hl : i < i')
    (hi' : i' ≤ n + 2) (hik : i ≠ k) (hik' : i' ≠ k) (hww : ∀ r, r ≤ q → sk i (a.f r) = sk i' (a'.f r)) :
    (X.obj (q : Nat)).eqv ((h.x i).app q (⟨a⟩, κ)) ((h.x i').app q (⟨a'⟩, κ)) :=
  match i', hl, hi', hik', hww with
  | 0, hl, _, _, _ => absurd hl (Nat.not_lt_zero _)
  | _ + 1, hl, hi', hik', hww => canH_two h κ a a' hl hi' hik hik' hww

theorem canH_unique {q : Nat} {z : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car} {x y : (X.obj (q : Nat)).car}
    (hx : CanH h z x) (hy : CanH h z y) : (X.obj (q : Nat)).eqv x y :=
  match hx, hy with
  | ⟨i, a, hi, hik, hw, hxv⟩, ⟨i', a', hi', hik', hw', hyv⟩ =>
    have hww : ∀ r, r ≤ q → sk i (a.f r) = sk i' (a'.f r) := fun r hr => (hw r hr).symm.trans (hw' r hr)
    have mid : (X.obj (q : Nat)).eqv ((h.x i).app q (⟨a⟩, z.2)) ((h.x i').app q (⟨a'⟩, z.2)) :=
      match Nat.lt_or_ge i i' with
      | .inl hl => canH_lt h z.2 a a' hl hi' hik hik' hww
      | .inr hge => match Nat.lt_or_ge i' i with
        | .inl hl => (X.obj _).symm (canH_lt h z.2 a' a hl hi hik' hik (fun r hr => (hww r hr).symm))
        | .inr hge' => by
          have e : i = i' := Nat.le_antisymm hge' hge
          subst e
          exact (h.x i).app_eqv q (x := (⟨a⟩, z.2)) (y := (⟨a'⟩, z.2))
            ⟨fun r hr => sk_inj (hww r hr), (K.obj _).refl _⟩
    (X.obj _).trans hxv ((X.obj _).trans mid ((X.obj _).symm hyv))

theorem canH_eqv {q : Nat} {z z' : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car} {x : (X.obj (q : Nat)).car}
    (e : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).eqv z z') (hc : CanH h z x) : CanH h z' x :=
  match hc with
  | ⟨i, a, hi, hik, hw, hxv⟩ => ⟨i, a, hi, hik, fun r hr => (e.1 r hr).symm.trans (hw r hr),
      (X.obj _).trans hxv ((h.x i).app_eqv q ⟨fun _ _ => rfl, e.2⟩)⟩

theorem canH_map {q' q : Nat} (g : DHom q' q) {z : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car}
    {x : (X.obj (q : Nat)).car} (hc : CanH h z x) :
    CanH h (mp (SProd (Simp.{w} (n + 2)) K) g z) (mp X g x) :=
  match hc with
  | ⟨i, a, hi, hik, hw, hxv⟩ => ⟨i, dComp g a, hi, hik, fun r hr => hw (g.f r) (g.bound r hr),
      (X.obj _).trans (mp_eqv X g hxv) ((X.obj _).symm ((h.x i).nat g (⟨a⟩, z.2)))⟩

theorem canH_ex {q : Nat} (z : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car) (hz : (AH K n k).P q z) :
    ∃ x, CanH h z x :=
  match hz with
  | ⟨i, hi, hik, hm⟩ => ⟨_, i, unsk z.1.down i hi, hi, hik, unsk_spec z.1.down hi hm, (X.obj _).refl _⟩

/-- the horn as a partial map on Lambda^(n+2)_k x K -/
def hornMap : PMap (AH K n k) X where
  app _ z hz := Kw.ch (CanH h z) (canH_ex h z hz)
  app_eqv _ {z z'} e hz hz' := canH_unique h (canH_eqv h e (Kw.ch_spec (CanH h z) (canH_ex h z hz)))
    (Kw.ch_spec (CanH h z') (canH_ex h z' hz'))
  nat {_ _} g z hz := canH_unique h
    (Kw.ch_spec (CanH h (mp (SProd (Simp.{w} (n + 2)) K) g z)) (canH_ex h _ ((AH K n k).P_map g z hz)))
    (canH_map h g (Kw.ch_spec (CanH h z) (canH_ex h z hz)))

theorem hornMap_spec {q : Nat} (z : ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car) (hz : (AH K n k).P q z) :
    CanH h z ((hornMap Kw h).app q z hz) :=
  Kw.ch_spec _ _

end hornglue

end IC

end Found

#print axioms Found.IC.Rf_cases
#print axioms Found.IC.rs_id
#print axioms Found.IC.canH_unique
#print axioms Found.IC.hornMap
#print axioms Found.IC.mn2_le
#print axioms Found.IC.mn2_gt
#print axioms Found.IC.mn2_le_l
#print axioms Found.IC.mn2_le_r
#print axioms Found.IC.le_mn2
#print axioms Found.IC.mn2_cases
#print axioms Found.IC.mx2_cases
#print axioms Found.IC.mx2_mono
#print axioms Found.IC.mn2_mono
#print axioms Found.IC.lo_0
#print axioms Found.IC.lo_pos
#print axioms Found.IC.hi_lo
#print axioms Found.IC.hi_2
#print axioms Found.IC.lo_mono
#print axioms Found.IC.k_le_hi
#print axioms Found.IC.hi_le
#print axioms Found.IC.hi_mono
#print axioms Found.IC.Rf_mono
#print axioms Found.IC.Rf_le
#print axioms Found.IC.Rf_ge_k
#print axioms Found.IC.Rf_le_k
#print axioms Found.IC.canH_two
#print axioms Found.IC.canH_lt
#print axioms Found.IC.canH_eqv
#print axioms Found.IC.canH_map
#print axioms Found.IC.canH_ex
#print axioms Found.IC.hornMap_spec
