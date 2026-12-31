/-
  ym/TwSplit — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 9): the shells of a box whose sides are ρ times
  the side allowed by the chain, divided into 4 ρ³ families.
  G n is the list of the modes of the shell n of a box with the side parameter ρ h: at most 26 n² modes, each with (ρ h)² m ≥ 4 n².  The chain has
  2T ≥ 4h sites.  The shell n = ρ (j + 1) + s, s < ρ, becomes part of the shells j of 4 ρ² families, each with at most 26 (j + 1)² modes.
    Bd       the two bounds of a list with M families; cat: they multiply when lists are joined
    ck_eq    a list of at most k n members is the product of k pieces with at most n members
    one_s    the shells ρ (j + 1) + s, j < J, for one s: 4 ρ² families
    groups   **∏ dt ≤ ∏ (dt + τ) and 3^M ∏ (dt + τ) ≤ 16^M ∏ dt over the shells ρ (j + 1) + s with s < ρ, j < J, for M = 4 ρ³ and every J**
    low_c    the modes of the shells 1, …, ρ − 1 have 4 ≤ ρ² dt, which is the condition of TwGroup.few
  The constant depends on ρ only.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwGroup
import ym.RingSwap

namespace TwSplit

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN cN_add)
open TwGroup (pw pw_nn mul2 al fam)
open RingSwap (pn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## pieces of a list -/

def tk {A : Type} : Nat → List A → List A
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tk n l

def dr {A : Type} : Nat → List A → List A
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dr n l

theorem tk_len {A : Type} : ∀ (n : Nat) (l : List A), (tk n l).length ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: l => Nat.succ_le_succ (tk_len n l)

theorem tk_mem {A : Type} (P : A → Prop) : ∀ (n : Nat) (l : List A), (∀ a, a ∈ l → P a) → ∀ a, a ∈ tk n l → P a
  | 0, _, _, _, m => nomatch m
  | _ + 1, [], _, _, m => nomatch m
  | n + 1, b :: l, h, a, m => by
    cases m with
    | head => exact h b (List.Mem.head _)
    | tail _ m => exact tk_mem P n l (fun x hx => h x (List.Mem.tail _ hx)) a m

theorem dr_mem {A : Type} (P : A → Prop) : ∀ (n : Nat) (l : List A), (∀ a, a ∈ l → P a) → ∀ a, a ∈ dr n l → P a
  | 0, _, h, a, m => h a m
  | _ + 1, [], _, _, m => nomatch m
  | n + 1, _ :: l, h, a, m => dr_mem P n l (fun x hx => h x (List.Mem.tail _ hx)) a m

theorem dr_len {A : Type} (k : Nat) : ∀ (n : Nat) (l : List A), l.length ≤ k + n → (dr n l).length ≤ k
  | 0, _, h => h
  | _ + 1, [], _ => Nat.zero_le _
  | n + 1, _ :: l, h => dr_len k n l (Nat.le_of_succ_le_succ h)

theorem pr_td {A : Type} (g : A → R) : ∀ (n : Nat) (l : List A), pr K g l = K.mul (pr K g (tk n l)) (pr K g (dr n l))
  | 0, _ => (K.one_mul _).symm
  | _ + 1, [] => (K.one_mul _).symm
  | n + 1, a :: l => by
    show K.mul (g a) (pr K g l) = K.mul (K.mul (g a) (pr K g (tk n l))) (pr K g (dr n l))
    rw [pr_td g n l]
    generalize pr K g (tk n l) = x
    generalize pr K g (dr n l) = y
    generalize g a = z
    lib_ring

/-- the piece number c with n members -/
def ck {A : Type} (n : Nat) (l : List A) : Nat → List A
  | 0 => tk n l
  | c + 1 => ck n (dr n l) c

theorem ck_len {A : Type} (n : Nat) : ∀ (c : Nat) (l : List A), (ck n l c).length ≤ n
  | 0, l => tk_len n l
  | c + 1, l => ck_len n c (dr n l)

theorem ck_mem {A : Type} (P : A → Prop) (n : Nat) : ∀ (c : Nat) (l : List A), (∀ a, a ∈ l → P a) → ∀ a, a ∈ ck n l c → P a
  | 0, l, h => tk_mem P n l h
  | c + 1, l, h => ck_mem P n c (dr n l) (dr_mem P n l h)

/-- the first factor of a product apart -/
theorem pn_hd (f : Nat → R) : ∀ k, pn K f (k + 1) = K.mul (f 0) (pn K (fun c => f (c + 1)) k)
  | 0 => by
    show K.mul K.one (f 0) = K.mul (f 0) K.one
    lib_ring
  | k + 1 => by
    show K.mul (pn K f (k + 1)) (f (k + 1)) = K.mul (f 0) (K.mul (pn K (fun c => f (c + 1)) k) (f (k + 1)))
    rw [pn_hd f k]
    generalize pn K (fun c => f (c + 1)) k = x
    lib_ring

/-- **a list as the product of its pieces** -/
theorem ck_eq {A : Type} (g : A → R) (n : Nat) : ∀ (k : Nat) (l : List A), l.length ≤ k * n → pr K g l = pn K (fun c => pr K g (ck n l c)) k
  | 0, l, h => by
    cases l with
    | nil => rfl
    | cons a l =>
      rw [Nat.zero_mul] at h
      exact nomatch h
  | k + 1, l, h => by
    rw [pn_hd K _ k, pr_td K g n l, ck_eq g n k (dr n l) (dr_len (k * n) n l (Nat.le_trans h (Nat.le_of_eq (by lib_nat))))]
    rfl

/-! ## the bounds of a list -/

section
variable (T : Nat) (τ : R → R)

def D (l : List R) : R := pr K (fun m => dt K m (T + T)) l
def S (l : List R) : R := pr K (fun m => K.add (dt K m (T + T)) (τ m)) l

/-- the bounds with M families, for the two products -/
def Bd (M : Nat) (d s : R) : Prop := O.le K.zero d ∧ O.le d s ∧ O.le (K.mul (pw K (cN K 3) M) s) (K.mul (pw K (cN K 16) M) d)

theorem pw_ad (a : R) (m : Nat) : ∀ n, pw K a (m + n) = K.mul (pw K a m) (pw K a n)
  | 0 => by
    show pw K a m = K.mul (pw K a m) K.one
    lib_ring
  | n + 1 => by
    show K.mul (pw K a (m + n)) a = K.mul (pw K a m) (K.mul (pw K a n) a)
    rw [pw_ad a m n]
    lib_ring

theorem Bd_0 (h1 : O.le K.zero K.one) : Bd K O 0 K.one K.one := ⟨h1, O.le_refl _, O.le_refl _⟩

/-- **the bounds multiply** -/
theorem cat (h1 : O.le K.zero K.one) (M N : Nat) (d s d' s' : R) (a : Bd K O M d s) (b : Bd K O N d' s') : Bd K O (M + N) (K.mul d d') (K.mul s s') := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  have p := pw_nn K O h1 (cN K 3) (SU2CharExp.cN_nn K O h1 3)
  refine ⟨O.mul_nonneg _ _ a0 b0, mul2 K O _ _ _ _ a0 b0 a1 b1, ?_⟩
  have m := mul2 K O _ _ _ _ (O.mul_nonneg _ _ (p M) (O.le_trans _ _ _ a0 a1)) (O.mul_nonneg _ _ (p N) (O.le_trans _ _ _ b0 b1)) a2 b2
  rw [pw_ad, pw_ad]
  refine of_cert K O _ _ _ (to_sub K O _ _ m) ?_
  generalize pw K (cN K 3) M = x
  generalize pw K (cN K 3) N = y
  generalize pw K (cN K 16) M = z
  generalize pw K (cN K 16) N = w
  lib_ring

/-- many lists with M families each -/
theorem cats (h1 : O.le K.zero K.one) (M : Nat) (d s : Nat → R) : ∀ n, (∀ i, i < n → Bd K O M (d i) (s i)) → Bd K O (n * M) (pn K d n) (pn K s n)
  | 0, _ => by
    rw [Nat.zero_mul]
    exact Bd_0 K O h1
  | n + 1, h => by
    have e : (n + 1) * M = n * M + M := by lib_nat
    rw [e]
    exact cat K O h1 _ _ _ _ _ _ (cats h1 M d s n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-! ## the families -/

/-- a product over the families and the shells, in the other order -/
theorem al_pn (g : R → R) (f : Nat → Nat → List R) (J : Nat) : ∀ k, pr K g (al f J k) = pn K (fun j => pn K (fun c => pr K g (f c j)) k) J
  | 0 => (RingSwap.pn_1 K J).symm
  | k + 1 => by
    show pr K g (flat (f k) J ++ al f J k) = pn K (fun j => K.mul (pn K (fun c => pr K g (f c j)) k) (pr K g (f k j))) J
    rw [pr_app, al_pn g f J k, RingSwap.pn_mu K (fun j => pn K (fun c => pr K g (f c j)) k) (fun j => pr K g (f k j)) J]
    have e : ∀ J, pr K g (flat (f k) J) = pn K (fun j => pr K g (f k j)) J := fun J => by
      induction J with
      | zero => rfl
      | succ J i =>
        show pr K g (f k J ++ flat (f k) J) = K.mul (pn K (fun j => pr K g (f k j)) J) (pr K g (f k J))
        rw [pr_app, i]
        lib_ring
    rw [e J]
    lib_ring

variable (h ρ : Nat) (G : Nat → List R) (Gl : ∀ n, (G n).length ≤ 26 * (n * n))
  (Gm : ∀ n m, m ∈ G n → O.le K.zero m ∧ O.le (K.mul (fo K) (K.mul (cN K n) (cN K n))) (K.mul (K.mul (cN K (ρ * h)) (cN K (ρ * h))) m))

/-- cN is monotone -/
theorem cN_mo (h1 : O.le K.zero K.one) (a b : Nat) : O.le (cN K a) (cN K (a + b)) := by
  rw [cN_add]
  exact of_cert K O _ _ _ (SU2CharExp.cN_nn K O h1 b) (by lib_ring)

theorem sq_mo (h1 : O.le K.zero K.one) (a b : Nat) : O.le (K.mul (cN K a) (cN K a)) (K.mul (cN K (a + b)) (cN K (a + b))) :=
  mul2 K O _ _ _ _ (SU2CharExp.cN_nn K O h1 a) (SU2CharExp.cN_nn K O h1 a) (cN_mo K O h1 a b) (cN_mo K O h1 a b)

theorem one_le (h1 : O.le K.zero K.one) (a : Nat) (ha : 0 < a) : O.le K.one (cN K a) := by
  cases a with
  | zero => exact nomatch ha
  | succ a => exact of_cert K O _ _ _ (SU2CharExp.cN_nn K O h1 a) (by
      show K.add (K.add K.one (cN K a)) (K.neg K.one) = cN K a
      lib_ring)

include Gm in
/-- the masses of the shell ρ (j + 1) + s are large enough for the shell j of the smaller box -/
theorem mass_s (h1 : O.le K.zero K.one) (hρ : 0 < ρ) (j s : Nat) (m : R) (hm : m ∈ G (ρ * (j + 1) + s)) : BoxModes.Lg K O h j m := by
  obtain ⟨m0, l⟩ := Gm _ m hm
  refine ⟨m0, TwistDet.can K O (K.mul (cN K ρ) (cN K ρ)) _ _ ?_ ?_⟩
  · have o := one_le K O h1 ρ hρ
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.one_mul K.one).symm) (mul2 K O _ _ _ _ h1 h1 o o)
  · have q := to_sub K O _ _ (sq_mo K O h1 (ρ * (j + 1)) s)
    have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
    have w := O.mul_nonneg _ _ f0 q
    have l' := to_sub K O _ _ l
    rw [SU2CharExp.cN_mul K ρ h] at l'
    rw [SU2CharExp.cN_mul K ρ (j + 1)] at w
    refine of_cert K O _ _ _ (nn_add K O _ _ l' w) ?_
    generalize cN K (ρ * (j + 1) + s) = x
    generalize cN K ρ = y
    generalize cN K h = z
    generalize cN K (j + 1) = u
    generalize fo K = v
    lib_ring

/-- the pieces of the shells for one s -/
def fs (s c j : Nat) : List R := ck (26 * ((j + 1) * (j + 1))) (G (ρ * (j + 1) + s)) c

include Gl in
theorem fs_eq (g : R → R) (s : Nat) (hs : s < ρ) (J : Nat) :
    pr K g (al (fs ρ G s) J (4 * (ρ * ρ))) = pn K (fun j => pr K g (G (ρ * (j + 1) + s))) J := by
  rw [al_pn]
  refine RingSwap.pn_cg K _ _ _ (fun j _ => (ck_eq K g _ _ _ (Nat.le_trans (Gl _) ?_)).symm)
  have a : ρ * (j + 1) + s ≤ ρ * (j + 1) + ρ * (j + 1) := Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt hs) (Nat.le_trans (Nat.le_add_left ρ (ρ * j)) (Nat.le_of_eq (by lib_nat)))) _
  refine Nat.le_trans (Nat.mul_le_mul_left 26 (Nat.mul_le_mul a a)) (Nat.le_of_eq ?_)
  lib_nat

variable (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
  (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (hT : h + h ≤ T)
  (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K))

include Gl Gm h1 hr r0 hq q0 hT t0 t4 in
/-- the shells ρ (j + 1) + s for one s -/
theorem one_s (hρ : 0 < ρ) (s : Nat) (hs : s < ρ) (J : Nat) :
    Bd K O (4 * (ρ * ρ)) (pn K (fun j => D K T (G (ρ * (j + 1) + s))) J) (pn K (fun j => S K T τ (G (ρ * (j + 1) + s))) J) := by
  have b := fam K O h1 r hr r0 q hq q0 h T hT (fs ρ G s) (fun c j => ck_len _ c _)
    (fun c j m hm => ck_mem (fun m => BoxModes.Lg K O h j m) _ c _ (fun m hm => mass_s K O h ρ G Gm h1 hρ j s m hm) m hm) J τ t0 t4 (4 * (ρ * ρ))
  rw [fs_eq K ρ G Gl _ s hs J, fs_eq K ρ G Gl _ s hs J] at b
  exact b

include Gl Gm h1 hr r0 hq q0 hT t0 t4 in
/-- **all shells from ρ on** -/
theorem groups (hρ : 0 < ρ) (J : Nat) :
    Bd K O (ρ * (4 * (ρ * ρ))) (pn K (fun s => pn K (fun j => D K T (G (ρ * (j + 1) + s))) J) ρ) (pn K (fun s => pn K (fun j => S K T τ (G (ρ * (j + 1) + s))) J) ρ) :=
  cats K O h1 _ _ _ ρ (fun s hs => one_s K O T τ h ρ G Gl Gm h1 r hr r0 q hq q0 hT t0 t4 hρ s hs J)

include Gm h1 hT in
/-- **the shells below ρ** -/
theorem low_c (n : Nat) (hn : 0 < n) (m : R) (hm : m ∈ G n) : O.le K.zero m ∧ O.le (fo K) (K.mul (K.mul (cN K ρ) (cN K ρ)) (dt K m (T + T))) := by
  obtain ⟨m0, l⟩ := Gm n m hm
  refine ⟨m0, ?_⟩
  obtain ⟨i, hi⟩ := BoxModes.exi h (T + T) (Nat.le_trans (Nat.le_add_right h h) (Nat.le_trans hT (Nat.le_add_right T T)))
  have a := to_sub K O _ _ (dt_low K O h1 m m0 (T + T))
  have b := O.mul_nonneg _ _ (to_sub K O _ _ (sq_mo K O h1 h i)) m0
  rw [hi] at b
  have o := one_le K O h1 n hn
  have c := to_sub K O _ _ (mul2 K O _ _ _ _ h1 h1 o o)
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have p := SU2CharExp.cN_nn K O h1 ρ
  have pp := O.mul_nonneg _ _ p p
  have l' := to_sub K O _ _ l
  rw [SU2CharExp.cN_mul K ρ h] at l'
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ l' (O.mul_nonneg _ _ f0 c)) (O.mul_nonneg _ _ pp (nn_add K O _ _ a b))) ?_
  generalize dt K m (T + T) = x
  generalize cN K (T + T) = y
  generalize cN K ρ = z
  generalize cN K h = u
  generalize cN K n = v
  generalize fo K = w
  lib_ring
end

end TwSplit
#print axioms TwSplit.tk_len
#print axioms TwSplit.tk_mem
#print axioms TwSplit.dr_mem
#print axioms TwSplit.dr_len
#print axioms TwSplit.pr_td
#print axioms TwSplit.ck_len
#print axioms TwSplit.ck_mem
#print axioms TwSplit.pn_hd
#print axioms TwSplit.ck_eq
#print axioms TwSplit.pw_ad
#print axioms TwSplit.Bd_0
#print axioms TwSplit.cat
#print axioms TwSplit.cats
#print axioms TwSplit.al_pn
#print axioms TwSplit.cN_mo
#print axioms TwSplit.sq_mo
#print axioms TwSplit.one_le
#print axioms TwSplit.mass_s
#print axioms TwSplit.fs_eq
#print axioms TwSplit.one_s
#print axioms TwSplit.groups
#print axioms TwSplit.low_c
