/-
  lib/PrincMinor.lean — T46 shared library, cycle 701 (G568a): index lists of principal minors (first part of G466 split 3).

    selL n f      indices in [0, n) where f is true (ascending)
    nthD l i      i-th element of a list (0 if absent);  lenL, mapL, appL own versions (avoiding traps like List.length_append)
    selL_lt       elements of selL n f are < n
    selL_congr    f = g on [0, n) ⇒ selL n f = selL n g
    selL_sk       r ≤ n, f r = false ⇒ mapL (sk r) (selL n (f ∘ sk r)) = selL (n + 1) f
    PM n f M      principal minor det M_S;  det_mix: det(mixF f I M) = PM n f M   (G568)
  Lean 4 core only, no axioms.
-/
import lib.UnitRow

namespace LibPrincMinor
open LibRowSubsets LibUnitRow

def appL : List Nat → List Nat → List Nat
  | [], l => l
  | a :: m, l => a :: appL m l

def mapL (g : Nat → Nat) : List Nat → List Nat
  | [] => []
  | a :: l => g a :: mapL g l

def selL : Nat → (Nat → Bool) → List Nat
  | 0, _ => []
  | n + 1, f => cond (f n) (appL (selL n f) [n]) (selL n f)

def AllL (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => P a ∧ AllL P l

theorem all_app (P : Nat → Prop) : ∀ (m l : List Nat), AllL P m → AllL P l → AllL P (appL m l)
  | [], _, _, h => h
  | _ :: m, l, ⟨h1, h2⟩, h => ⟨h1, all_app P m l h2 h⟩

theorem all_mono (P Q : Nat → Prop) (hPQ : ∀ x, P x → Q x) : ∀ l, AllL P l → AllL Q l
  | [], _ => trivial
  | _ :: l, ⟨h1, h2⟩ => ⟨hPQ _ h1, all_mono P Q hPQ l h2⟩

theorem selL_lt : ∀ (n : Nat) (f : Nat → Bool), AllL (fun x => x < n) (selL n f)
  | 0, _ => trivial
  | n + 1, f => by
    have ih := all_mono _ _ (fun x (h : x < n) => Nat.lt_succ_of_lt h) _ (selL_lt n f)
    show AllL _ (cond (f n) _ _)
    cases f n with
    | true => exact all_app _ _ _ ih ⟨Nat.lt_succ_self n, trivial⟩
    | false => exact ih

theorem selL_congr : ∀ (n : Nat) (f g : Nat → Bool), (∀ i, i < n → f i = g i) → selL n f = selL n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show cond (f n) _ _ = cond (g n) _ _
    rw [h n (Nat.lt_succ_self n), selL_congr n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem map_app (g : Nat → Nat) : ∀ (m l : List Nat), mapL g (appL m l) = appL (mapL g m) (mapL g l)
  | [], _ => rfl
  | a :: m, l => by show g a :: mapL g (appL m l) = g a :: appL (mapL g m) (mapL g l); rw [map_app g m l]

theorem map_id_on (g : Nat → Nat) : ∀ l, AllL (fun x => g x = x) l → mapL g l = l
  | [], _ => rfl
  | a :: l, ⟨h1, h2⟩ => by show g a :: mapL g l = a :: l; rw [h1, map_id_on g l h2]

theorem sk_lt {r i : Nat} (h : i < r) : sk r i = i := by unfold sk; rw [blt_true h]; rfl
theorem sk_ge {r i : Nat} (h : r ≤ i) : sk r i = i + 1 := by unfold sk; rw [blt_false h]; rfl

/-- **Index lists and deletion.** -/
theorem selL_sk (f : Nat → Bool) (r : Nat) (hr : f r = false) :
    ∀ n, r ≤ n → mapL (sk r) (selL n (fun i => f (sk r i))) = selL (n + 1) f
  | n, h => by
    induction n with
    | zero =>
      have r0 : r = 0 := Nat.le_antisymm h (Nat.zero_le _)
      subst r0
      show [] = cond (f 0) _ _; rw [hr]; rfl
    | succ m ih =>
      cases Nat.lt_or_ge r (m + 1) with
      | inl hlt =>
        have hrm : r ≤ m := Nat.le_of_lt_succ hlt
        show mapL (sk r) (cond (f (sk r m)) (appL (selL m (fun i => f (sk r i))) [m]) (selL m (fun i => f (sk r i))))
          = cond (f (m + 1)) (appL (selL (m + 1) f) [m + 1]) (selL (m + 1) f)
        rw [sk_ge hrm]
        cases f (m + 1) with
        | true => show mapL (sk r) (appL _ [m]) = _; rw [map_app, ih hrm]; show appL _ [sk r m] = _; rw [sk_ge hrm]; rfl
        | false => exact ih hrm
      | inr hge =>
        have hr' : r = m + 1 := Nat.le_antisymm h hge
        subst hr'
        -- every element < m + 1, so sk is the identity
        have hid : mapL (sk (m + 1)) (selL (m + 1) (fun i => f (sk (m + 1) i))) = selL (m + 1) (fun i => f (sk (m + 1) i)) :=
          map_id_on _ _ (all_mono _ _ (fun x hx => sk_lt hx) _ (selL_lt (m + 1) _))
        rw [hid, selL_congr (m + 1) _ f (fun i hi => by rw [sk_lt hi])]
        show _ = cond (f (m + 1)) _ _; rw [hr]; rfl

def lenL : List Nat → Nat
  | [] => 0
  | _ :: l => lenL l + 1

def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthD l i

theorem len_map (g : Nat → Nat) : ∀ l, lenL (mapL g l) = lenL l
  | [] => rfl
  | _ :: l => by show lenL (mapL g l) + 1 = lenL l + 1; rw [len_map g l]

theorem nth_map (g : Nat → Nat) : ∀ (l : List Nat) (i : Nat), i < lenL l → nthD (mapL g l) i = g (nthD l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_map g l i (Nat.lt_of_succ_lt_succ h)

theorem len_app1 : ∀ (l : List Nat) (a : Nat), lenL (appL l [a]) = lenL l + 1
  | [], _ => rfl
  | _ :: l, a => by show lenL (appL l [a]) + 1 = lenL l + 1 + 1; rw [len_app1 l a]

theorem nth_app_lt : ∀ (l : List Nat) (a i : Nat), i < lenL l → nthD (appL l [a]) i = nthD l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, a, i + 1, h => nth_app_lt l a i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_eq : ∀ (l : List Nat) (a : Nat), nthD (appL l [a]) (lenL l) = a
  | [], _ => rfl
  | _ :: l, a => nth_app_eq l a

/-- If all are true, selL n f = [0, …, n−1]. -/
theorem selL_all : ∀ (n : Nat) (f : Nat → Bool), (∀ i, i < n → f i = true) →
    lenL (selL n f) = n ∧ ∀ i, i < n → nthD (selL n f) i = i
  | 0, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, f, h => by
    obtain ⟨h1, h2⟩ := selL_all n f (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn : f n = true := h n (Nat.lt_succ_self n)
    show lenL (cond (f n) _ _) = _ ∧ ∀ i, i < n + 1 → nthD (cond (f n) _ _) i = i
    rw [hn]
    refine ⟨by show lenL (appL (selL n f) [n]) = n + 1; rw [len_app1, h1], fun i hi => ?_⟩
    show nthD (appL (selL n f) [n]) i = i
    cases Nat.lt_or_ge i n with
    | inl hlt => rw [nth_app_lt _ _ _ (by rw [h1]; exact hlt), h2 i hlt]
    | inr hge =>
      have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      subst this
      have e := nth_app_eq (selL i f) i
      rw [h1] at e; exact e

variable {R : Type} (K : DetChain.CRing R)

/-- Principal minor det M_S (S = indices where f is true). -/
def PM (n : Nat) (f : Nat → Bool) (M : Nat → Nat → R) : R :=
  LibDet.det K (lenL (selL n f)) (fun i j => M (nthD (selL n f) i) (nthD (selL n f) j))

theorem search_false (f : Nat → Bool) : ∀ n, (∃ r, r < n ∧ f r = false) ∨ (∀ r, r < n → f r = true)
  | 0 => Or.inr (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 => by
    rcases search_false f n with ⟨r, h1, h2⟩ | hall
    · exact Or.inl ⟨r, Nat.lt_succ_of_lt h1, h2⟩
    · cases hb : f n with
      | false => exact Or.inl ⟨n, Nat.lt_succ_self n, hb⟩
      | true =>
        refine Or.inr (fun r hr => ?_)
        cases Nat.lt_or_ge r n with
        | inl h => exact hall r h
        | inr h => rw [Nat.le_antisymm (Nat.le_of_lt_succ hr) h]; exact hb

theorem idM_eq (i : Nat) : LibDet.idM K i i = K.one := by
  show LibLegSum.indK (LibSum.toSemi K) (decide (i = i)) = _; rw [decide_eq_true rfl]; rfl
theorem idM_ne {i j : Nat} (h : i ≠ j) : LibDet.idM K i j = K.zero := by
  show LibLegSum.indK (LibSum.toSemi K) (decide (i = j)) = _; rw [decide_eq_false h]; rfl

theorem sk_inj (r : Nat) {i j : Nat} (h : sk r i = sk r j) : i = j := by
  cases Nat.lt_or_ge i r with
  | inl hi =>
    cases Nat.lt_or_ge j r with
    | inl hj => rw [sk_lt hi, sk_lt hj] at h; exact h
    | inr hj => rw [sk_lt hi, sk_ge hj] at h; exact absurd hi (by rw [h]; exact Nat.not_lt_of_le (Nat.le_succ_of_le hj))
  | inr hi =>
    cases Nat.lt_or_ge j r with
    | inl hj => rw [sk_ge hi, sk_lt hj] at h; exact absurd hj (by rw [← h]; exact Nat.not_lt_of_le (Nat.le_succ_of_le hi))
    | inr hj => rw [sk_ge hi, sk_ge hj] at h; exact Nat.succ.inj h

theorem sg_sq : ∀ m, K.mul (LibDet.sg K m) (LibDet.sg K m) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | m + 1 => by
    have e2 : K.mul (LibDet.sg K (m + 1)) (LibDet.sg K (m + 1)) = K.mul (LibDet.sg K m) (LibDet.sg K m) := by
      show K.mul (K.mul (LibDet.sg K m) (K.neg K.one)) (K.mul (LibDet.sg K m) (K.neg K.one)) = _
      generalize LibDet.sg K m = a; lib_ring
    rw [e2]; exact sg_sq m

/-- **det of the mixed matrix (identity rows + rows of M) = principal minor.** -/
theorem det_mix : ∀ (n : Nat) (f : Nat → Bool) (M : Nat → Nat → R),
    LibDet.det K n (mixF f (LibDet.idM K) M) = PM K n f M
  | 0, _, _ => rfl
  | n + 1, f, M => by
    rcases search_false f (n + 1) with ⟨r, hr, hfr⟩ | hall
    · have hrow1 : mixF f (LibDet.idM K) M r r = K.one := by
        show cond (f r) _ _ = _; rw [hfr]; exact idM_eq K r
      have hrow0 : ∀ j, j ≠ r → mixF f (LibDet.idM K) M r j = K.zero := by
        intro j hj; show cond (f r) _ _ = _; rw [hfr]; exact idM_ne K (fun e => hj e.symm)
      rw [det_unit_row K n r r hr hr _ hrow1 hrow0, sg_sq]
      have hdel : LibDet.det K n (del r r (mixF f (LibDet.idM K) M)) = LibDet.det K n (mixF (fun i => f (sk r i)) (LibDet.idM K) (del r r M)) := by
        apply LibDet.det_ext; intro i j _ _
        show cond (f (sk r i)) (M (sk r i) (sk r j)) (LibDet.idM K (sk r i) (sk r j)) = cond (f (sk r i)) (M (sk r i) (sk r j)) (LibDet.idM K i j)
        cases Nat.decEq i j with
        | isTrue e => subst e; rw [idM_eq K, idM_eq K]
        | isFalse e => rw [idM_ne K e, idM_ne K (fun e' => e (sk_inj r e'))]
      rw [hdel, det_mix n _ (del r r M)]
      unfold PM
      have hsel := selL_sk f r hfr n (Nat.le_of_lt_succ hr)
      rw [← hsel, len_map]
      have one_mul' : ∀ x : R, K.mul K.one x = x := fun x => by lib_ring
      rw [one_mul']
      apply LibDet.det_ext; intro i j hi hj
      show M (sk r (nthD _ i)) (sk r (nthD _ j)) = M (nthD (mapL (sk r) _) i) (nthD (mapL (sk r) _) j)
      rw [nth_map _ _ i hi, nth_map _ _ j hj]
    · obtain ⟨h1, h2⟩ := selL_all (n + 1) f hall
      unfold PM
      rw [h1]
      apply LibDet.det_ext; intro i j hi hj
      show cond (f i) (M i j) _ = M (nthD _ i) (nthD _ j)
      rw [hall i hi, h2 i hi, h2 j hj]; rfl

end LibPrincMinor

#print axioms LibPrincMinor.selL_lt
#print axioms LibPrincMinor.selL_sk
#print axioms LibPrincMinor.det_mix

#print axioms LibPrincMinor.all_app
#print axioms LibPrincMinor.all_mono
#print axioms LibPrincMinor.selL_congr
#print axioms LibPrincMinor.map_app
#print axioms LibPrincMinor.map_id_on
#print axioms LibPrincMinor.sk_lt
#print axioms LibPrincMinor.sk_ge
#print axioms LibPrincMinor.len_map
#print axioms LibPrincMinor.nth_map
#print axioms LibPrincMinor.len_app1
#print axioms LibPrincMinor.nth_app_lt
#print axioms LibPrincMinor.nth_app_eq
#print axioms LibPrincMinor.selL_all
#print axioms LibPrincMinor.search_false
#print axioms LibPrincMinor.idM_eq
#print axioms LibPrincMinor.idM_ne
#print axioms LibPrincMinor.sk_inj
#print axioms LibPrincMinor.sg_sq
