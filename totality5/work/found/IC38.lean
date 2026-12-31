/-
  T153 ((infinity,1)-categories), part 38. found/IC38 — function complexes
  into Kan complexes: if Y is a Kan complex then so is Fun(K, Y), for every
  simplicial set K (inside the classical point).  A horn Lambda^N_k x K
  (N = n + 2) is a retract of a subcomplex along which Kan complexes extend:
    k < N:  {0} x B ∪ Delta^1 x (Lambda^N_k x K), retraction
            r(0,y) = min(y,k), r(1,y) = y, section s(y) = (1,y)   (IC35);
    0 < k:  {1} x B ∪ Delta^1 x (Lambda^N_k x K), retraction
            r(0,y) = y, r(1,y) = max(y,k), section s(y) = (0,y)   (IC37),
  with B = Delta^N x K.  The horn is pulled back along r x id (IC30 glues it
  into a partial map), extended, and restricted along s x id.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC37

namespace Found

namespace IC

open Simp

universe w

/-! ## constant maps to [1] -/

def c1D (q : Nat) : DHom q 1 := ⟨fun _ => 1, fun _ _ => Nat.le_refl 1, fun _ _ => Nat.le_refl 1⟩
def c0D (q : Nat) : DHom q 1 := ⟨fun _ => 0, fun _ _ => Nat.le_refl 0, fun _ _ => Nat.zero_le 1⟩

theorem eq0_of_ne1 {x : Nat} (hb : x ≤ 1) (h : x ≠ 1) : x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hb h))

theorem pos_of_ne0' {x : Nat} (h : x ≠ 0) : 1 ≤ x :=
  match x, h with
  | 0, h => absurd rfl h
  | _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)

/-! ## the lower retraction r(0,y) = min(y,k), r(1,y) = y -/

section retrA

variable {N k : Nat} (hkN : k ≤ N)

def hiA (N k x : Nat) : Nat := cond (gtb 1 x) k N

theorem hiA_0 : hiA N k 0 = k := rfl
theorem hiA_pos {x : Nat} (h : 1 ≤ x) : hiA N k x = N := congrArg (fun t => cond t k N) (le_gtb 1 x h)

include hkN in
theorem hiA_le (x : Nat) : hiA N k x ≤ N :=
  match Nat.lt_or_ge x 1 with
  | .inl h0 => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0), hiA_0]; exact hkN
  | .inr h1 => by rw [hiA_pos h1]; exact Nat.le_refl N

include hkN in
theorem hiA_mono {x x' : Nat} (h : x ≤ x') : hiA N k x ≤ hiA N k x' :=
  match Nat.lt_or_ge x' 1 with
  | .inl h0 => by
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0),
      Nat.eq_zero_of_le_zero (Nat.le_trans h (Nat.le_of_lt_succ h0))]
    exact Nat.le_refl _
  | .inr h1 => by rw [hiA_pos h1]; exact hiA_le hkN x

/-- r(x, y) = min(y, hi x) -/
def RA (N k x y : Nat) : Nat := mn2 y (hiA N k x)

include hkN in
theorem RA_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : RA N k x y ≤ RA N k x' y' :=
  mn2_mono hy (hiA_mono hkN hx)

include hkN in
theorem RA_le (x y : Nat) : RA N k x y ≤ N := Nat.le_trans (mn2_le_r _ _) (hiA_le hkN x)

theorem RA_le_k (y : Nat) : RA N k 0 y ≤ k := mn2_le_r _ _

theorem RA_cases (x : Nat) {y : Nat} (hy : y ≤ N) : RA N k x y = y ∨ RA N k x y = k :=
  match mn2_cases y (hiA N k x), Nat.lt_or_ge x 1 with
  | .inl e, _ => .inl e
  | .inr e, .inl h0 => .inr (by
      have e0 : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
      subst e0
      exact e)
  | .inr e, .inr h1 => .inl (Nat.le_antisymm (mn2_le_l _ _)
      (Nat.le_trans hy (Nat.le_of_eq (e.trans (hiA_pos h1)).symm)))

theorem RA_s {y : Nat} (hy : y ≤ N) : RA N k 1 y = y := mn2_le hy

end retrA

def rDA {q N : Nat} (k : Nat) (hkN : k ≤ N) (u : DHom q 1) (α : DHom q N) : DHom q N :=
  ⟨fun t => RA N k (u.f t) (α.f t), fun t ht => RA_mono hkN (u.mono t ht) (α.mono t ht),
    fun _ _ => RA_le hkN _ _⟩

/-! ## the upper retraction r(0,y) = y, r(1,y) = max(y,k) -/

/-- r(x, y) = max(y, lo x) -/
def RB (k x y : Nat) : Nat := mx2 y (loR k x)

theorem RB_mono {k x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : RB k x y ≤ RB k x' y' :=
  mx2_mono hy (lo_mono hx)

theorem RB_le {N k : Nat} (hkN : k ≤ N) (x : Nat) {y : Nat} (hy : y ≤ N) : RB k x y ≤ N :=
  mx2_le hy (match Nat.lt_or_ge x 1 with
    | .inl h0 => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0), lo_0]; exact Nat.zero_le N
    | .inr h1 => by rw [lo_pos h1]; exact hkN)

theorem RB_ge_k {k x : Nat} (y : Nat) (h : 1 ≤ x) : k ≤ RB k x y := by
  show k ≤ mx2 y (loR k x)
  rw [lo_pos h]; exact le_mx2_r _ _

theorem RB_s {k : Nat} (y : Nat) : RB k 0 y = y := by
  show mx2 y (loR k 0) = y
  rw [lo_0]
  exact match mx2_cases y 0 with
    | .inl e => e
    | .inr e => e.trans (Nat.eq_zero_of_le_zero (Nat.le_trans (le_mx2_l y 0) (Nat.le_of_eq e))).symm

theorem RB_cases {k : Nat} (x y : Nat) : RB k x y = y ∨ RB k x y = k :=
  match mx2_cases y (loR k x), Nat.lt_or_ge x 1 with
  | .inl e, _ => .inl e
  | .inr e, .inr h1 => .inr (e.trans (lo_pos h1))
  | .inr e, .inl h0 => .inl (by
      have e0 : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
      subst e0
      exact RB_s y)

def rDB {q N : Nat} (k : Nat) (hkN : k ≤ N) (u : DHom q 1) (α : DHom q N) : DHom q N :=
  ⟨fun t => RB k (u.f t) (α.f t), fun t ht => RB_mono (u.mono t ht) (α.mono t ht),
    fun t ht => RB_le hkN _ (α.bound t ht)⟩

/-! ## the horn pulled back along r x id -/

section funk

variable {K X : SSet.{w}} {n k : Nat} (hkN : k ≤ n + 2)

def rptA {q : Nat} (z : ((SProd (Simp.{w} 1) (SProd (Simp.{w} (n + 2)) K)).obj (q : Nat)).car) :
    ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car :=
  (⟨rDA k hkN z.1.down z.2.1.down⟩, z.2.2)

def rptB {q : Nat} (z : ((SProd (Simp.{w} 1) (SProd (Simp.{w} (n + 2)) K)).obj (q : Nat)).car) :
    ((SProd (Simp.{w} (n + 2)) K).obj (q : Nat)).car :=
  (⟨rDB k hkN z.1.down z.2.1.down⟩, z.2.2)

include hkN in
theorem rptA_in (hk : k < n + 2) {q : Nat}
    (z : ((SProd (Simp.{w} 1) (SProd (Simp.{w} (n + 2)) K)).obj (q : Nat)).car) (hz : (LA1 (AH K n k)).P q z) :
    (AH K n k).P q (rptA hkN z) :=
  match hz with
  | .inl h0 => ⟨n + 2, Nat.le_refl _, fun e => ne_of_lt' hk e.symm,
      fun r hr e => by
        have hx : z.1.down.f r = 0 := eq0_of_ne1 (z.1.down.bound r hr) (h0 r hr)
        have hle : RA (n + 2) k (z.1.down.f r) (z.2.1.down.f r) ≤ k := by rw [hx]; exact RA_le_k _
        exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_of_eq e.symm) hle))⟩
  | .inr ⟨i, hi, hik, hm⟩ => ⟨i, hi, hik, fun r hr e =>
      (RA_cases (z.1.down.f r) (z.2.1.down.bound r hr)).elim (fun e' => hm r hr (e'.symm.trans e))
        (fun e' => hik (e.symm.trans e'))⟩

include hkN in
theorem rptB_in (hk0 : 0 < k) {q : Nat}
    (z : ((SProd (Simp.{w} 1) (SProd (Simp.{w} (n + 2)) K)).obj (q : Nat)).car) (hz : (LA1e (AH K n k)).P q z) :
    (AH K n k).P q (rptB hkN z) :=
  match hz with
  | .inl h1 => ⟨0, Nat.zero_le _, fun e => ne_of_lt' hk0 e,
      fun r hr e => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hk0
        (Nat.le_trans (RB_ge_k _ (pos_of_ne0' (h1 r hr))) (Nat.le_of_eq e)))⟩
  | .inr ⟨i, hi, hik, hm⟩ => ⟨i, hi, hik, fun r hr e =>
      (RB_cases (z.1.down.f r) (z.2.1.down.f r)).elim (fun e' => hm r hr (e'.symm.trans e))
        (fun e' => hik (e.symm.trans e'))⟩

/-- the horn, pulled back along r x id (lower end) -/
def hornRA (Kw : ClW.{w}) (hk : k < n + 2) (h : Horn (FunS K X) n k) : PMap (LA1 (AH K n k)) X where
  app q z hz := (hornMap Kw h).app q (rptA hkN z) (rptA_in hkN hk z hz)
  app_eqv q {z z'} e _ _ := (hornMap Kw h).app_eqv q (z := rptA hkN z) (z' := rptA hkN z')
    ⟨fun r hr => by
      show RA (n + 2) k (z.1.down.f r) (z.2.1.down.f r) = RA (n + 2) k (z'.1.down.f r) (z'.2.1.down.f r)
      rw [e.1 r hr, e.2.1 r hr], e.2.2⟩ _ _
  nat {q' _} g z hz := (X.obj _).trans ((hornMap Kw h).app_eqv q'
      (z := rptA hkN (mp (SProd (Simp.{w} 1) (SProd (Simp.{w} (n + 2)) K)) g z))
      (z' := mp (SProd (Simp.{w} (n + 2)) K) g (rptA hkN z)) ⟨fun _ _ => rfl, (K.obj _).refl _⟩ _ _)
    ((hornMap Kw h).nat g (rptA hkN z) (rptA_in hkN hk z hz))

/-- the horn, pulled back along r x id (upper end) -/
def hornRB (Kw : ClW.{w}) (hk0 : 0 < k) (h : Horn (FunS K X) n k) : PMap (LA1e (AH K n k)) X where
  app q z hz := (hornMap Kw h).app q (rptB hkN z) (rptB_in hkN hk0 z hz)
  app_eqv q {z z'} e _ _ := (hornMap Kw h).app_eqv q (z := rptB hkN z) (z' := rptB hkN z')
    ⟨fun r hr => by
      show RB k (z.1.down.f r) (z.2.1.down.f r) = RB k (z'.1.down.f r) (z'.2.1.down.f r)
      rw [e.1 r hr, e.2.1 r hr], e.2.2⟩ _ _
  nat {q' _} g z hz := (X.obj _).trans ((hornMap Kw h).app_eqv q'
      (z := rptB hkN (mp (SProd (Simp.{w} 1) (SProd (Simp.{w} (n + 2)) K)) g z))
      (z' := mp (SProd (Simp.{w} (n + 2)) K) g (rptB hkN z)) ⟨fun _ _ => rfl, (K.obj _).refl _⟩ _ _)
    ((hornMap Kw h).nat g (rptB hkN z) (rptB_in hkN hk0 z hz))

end funk

/-- horns of Fun(K, Y) with k < n + 2 fill -/
theorem fun_kanA (Kw : ClW.{w}) (Kc : CP.Classical') {K X : SSet.{w}} (hK : Kan X) {n k : Nat}
    (hk : k < n + 2) (h : Horn (FunS K X) n k) : ∃ σ, Fills h σ :=
  have hkN : k ≤ n + 2 := Nat.le_of_lt hk
  match lam1_ext Kw Kc hK (AH K n k) (hornRA hkN Kw hk h) with
  | ⟨Φ, hΦ⟩ => ⟨{
      app := fun q z => Φ.app q (⟨c1D q⟩, z)
      app_eqv := fun q {_ _} e => Φ.app_eqv q ⟨fun _ _ => rfl, e⟩
      nat := fun {_ _} g z => (X.obj _).trans
        (Φ.app_eqv _ ⟨fun _ _ => rfl, ⟨fun _ _ => rfl, (K.obj _).refl _⟩⟩)
        (Φ.nat g (⟨c1D _⟩, z)) },
    fun i hi hik q z =>
      have hLA : (LA1 (AH K n k)).P q (⟨c1D q⟩, (⟨dComp z.1.down (face (n + 1) i)⟩, z.2)) :=
        .inr ⟨i, hi, hik, fun r _ => sk_ne i (z.1.down.f r)⟩
      (X.obj _).trans (hΦ q _ hLA)
        (canH_unique h (hornMap_spec Kw h _ (rptA_in hkN hk _ hLA))
          ⟨i, z.1.down, hi, hik, fun r hr => RA_s ((face (n + 1) i).bound _ (z.1.down.bound r hr)),
            (X.obj _).refl _⟩)⟩

/-- horns of Fun(K, Y) with 0 < k fill -/
theorem fun_kanB (Kw : ClW.{w}) (Kc : CP.Classical') {K X : SSet.{w}} (hK : Kan X) {n k : Nat}
    (hk0 : 0 < k) (hkN : k ≤ n + 2) (h : Horn (FunS K X) n k) : ∃ σ, Fills h σ :=
  match lam1_exte Kw Kc hK (AH K n k) (hornRB hkN Kw hk0 h) with
  | ⟨Φ, hΦ⟩ => ⟨{
      app := fun q z => Φ.app q (⟨c0D q⟩, z)
      app_eqv := fun q {_ _} e => Φ.app_eqv q ⟨fun _ _ => rfl, e⟩
      nat := fun {_ _} g z => (X.obj _).trans
        (Φ.app_eqv _ ⟨fun _ _ => rfl, ⟨fun _ _ => rfl, (K.obj _).refl _⟩⟩)
        (Φ.nat g (⟨c0D _⟩, z)) },
    fun i hi hik q z =>
      have hLA : (LA1e (AH K n k)).P q (⟨c0D q⟩, (⟨dComp z.1.down (face (n + 1) i)⟩, z.2)) :=
        .inr ⟨i, hi, hik, fun r _ => sk_ne i (z.1.down.f r)⟩
      (X.obj _).trans (hΦ q _ hLA)
        (canH_unique h (hornMap_spec Kw h _ (rptB_in hkN hk0 _ hLA))
          ⟨i, z.1.down, hi, hik, fun _ _ => RB_s _, (X.obj _).refl _⟩)⟩

/-- function complexes into a Kan complex are Kan complexes -/
theorem fun_kan (Kw : ClW.{w}) (Kc : CP.Classical') {K X : SSet.{w}} (hK : Kan X) : Kan (FunS K X) :=
  fun _ k hkN h => match k, hkN, h with
  | 0, _, h => fun_kanA Kw Kc hK (Nat.zero_lt_succ _) h
  | k' + 1, hkN, h => fun_kanB Kw Kc hK (Nat.zero_lt_succ k') hkN h

end IC

end Found

#print axioms Found.IC.RA_cases
#print axioms Found.IC.RB_cases
#print axioms Found.IC.rptA_in
#print axioms Found.IC.rptB_in
#print axioms Found.IC.hornRA
#print axioms Found.IC.hornRB
#print axioms Found.IC.fun_kanA
#print axioms Found.IC.fun_kanB
#print axioms Found.IC.fun_kan
#print axioms Found.IC.eq0_of_ne1
#print axioms Found.IC.pos_of_ne0'
#print axioms Found.IC.hiA_0
#print axioms Found.IC.hiA_pos
#print axioms Found.IC.hiA_le
#print axioms Found.IC.hiA_mono
#print axioms Found.IC.RA_mono
#print axioms Found.IC.RA_le
#print axioms Found.IC.RA_le_k
#print axioms Found.IC.RA_s
#print axioms Found.IC.RB_mono
#print axioms Found.IC.RB_le
#print axioms Found.IC.RB_ge_k
#print axioms Found.IC.RB_s
