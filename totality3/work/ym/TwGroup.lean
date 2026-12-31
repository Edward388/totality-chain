/-
  ym/TwGroup — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 8): the ratio of the determinants when the modes
  do not fit into one family of shells.
  When the chain is shorter than the other sides, the shells of the box hold more modes than ym/TwMass.ratio_g allows.  They are then divided
  into M families, each with at most 26 (j+1)² modes in the shell j, and a finite list of low modes.
    fam      **M families: ∏ dt ≤ ∏ (dt + τ) and 3^M ∏ (dt + τ) ≤ 16^M ∏ dt**
    few      a list of n modes with 4 ≤ c dt: ∏ (dt + τ) ≤ (1 + c)^n ∏ dt
    both     **together: 3^M ∏ (dt + τ) ≤ 16^M (1 + c)^n ∏ dt**
  So the constant depends on M, n and c only, that is on the ratio of the sides and not on their size, once the modes are divided in this way;
  the division of the shells of a given box is not written here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwMass

namespace TwGroup

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def pw (a : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw a n) a

theorem pw_nn (h1 : O.le K.zero K.one) (a : R) (h : O.le K.zero a) : ∀ n, O.le K.zero (pw K a n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ (pw_nn h1 a h n) h

theorem mul2 (a b c d : R) (a0 : O.le K.zero a) (c0 : O.le K.zero c) (h : O.le a b) (k : O.le c d) : O.le (K.mul a c) (K.mul b d) :=
  of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) (O.le_trans _ _ _ c0 k)) (O.mul_nonneg _ _ a0 (to_sub K O _ _ k))) (by lib_ring)

/-- the modes of the first M families -/
def al (f : Nat → Nat → List R) (J : Nat) : Nat → List R
  | 0 => []
  | i + 1 => flat (f i) J ++ al f J i

/-- **M families of shells** -/
theorem fam (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (h T : Nat) (hT : h + h ≤ T) (f : Nat → Nat → List R)
    (fl : ∀ i j, (f i j).length ≤ 26 * ((j + 1) * (j + 1))) (fg : ∀ i j m, m ∈ f i j → BoxModes.Lg K O h j m) (J : Nat)
    (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) : ∀ M,
    O.le K.zero (pr K (fun m => dt K m (T + T)) (al f J M)) ∧
    O.le (pr K (fun m => dt K m (T + T)) (al f J M)) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (al f J M)) ∧
    O.le (K.mul (pw K (cN K 3) M) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (al f J M))) (K.mul (pw K (cN K 16) M) (pr K (fun m => dt K m (T + T)) (al f J M)))
  | 0 => ⟨h1, O.le_refl _, O.le_refl _⟩
  | M + 1 => by
    obtain ⟨z, a, b⟩ := fam h1 r hr r0 q hq q0 h T hT f fl fg J τ t0 t4 M
    obtain ⟨a', b'⟩ := TwMass.ratio_g K O h1 r hr r0 q hq q0 h T hT (f M) (fl M) (fg M) J τ t0 t4
    have z' : O.le K.zero (pr K (fun m => dt K m (T + T)) (flat (f M) J)) :=
      pr_nn K O h1 _ _ (mem_flat (f M) (fun m => O.le K.zero (dt K m (T + T))) (fun j m hm => dt_nn K O h1 m (fg M j m hm).1 (T + T)) J)
    show O.le K.zero (pr K _ (flat (f M) J ++ al f J M)) ∧ O.le (pr K _ (flat (f M) J ++ al f J M)) (pr K _ (flat (f M) J ++ al f J M)) ∧
      O.le (K.mul (K.mul (pw K (cN K 3) M) (cN K 3)) (pr K _ (flat (f M) J ++ al f J M))) (K.mul (K.mul (pw K (cN K 16) M) (cN K 16)) (pr K _ (flat (f M) J ++ al f J M)))
    rw [pr_app, pr_app]
    refine ⟨O.mul_nonneg _ _ z' z, mul2 K O _ _ _ _ z' z a' a, ?_⟩
    have p3 := pw_nn K O h1 (cN K 3) (SU2CharExp.cN_nn K O h1 3) M
    have m := mul2 K O _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (O.le_trans _ _ _ z' a')) (O.mul_nonneg _ _ p3 (O.le_trans _ _ _ z a)) b' b
    refine of_cert K O _ _ _ (to_sub K O _ _ m) ?_
    generalize pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (f M) J) = x1
    generalize pr K (fun m => K.add (dt K m (T + T)) (τ m)) (al f J M) = x2
    generalize pr K (fun m => dt K m (T + T)) (flat (f M) J) = x3
    generalize pr K (fun m => dt K m (T + T)) (al f J M) = x4
    generalize cN K 3 = c
    generalize cN K 16 = d
    generalize pw K c M = u
    generalize pw K d M = v
    lib_ring

/-- **finitely many low modes** -/
theorem few (h1 : O.le K.zero K.one) (g τ : R → R) (c : R) (c0 : O.le K.zero c) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) : ∀ l : List R,
    (∀ m, m ∈ l → O.le K.zero (g m) ∧ O.le (fo K) (K.mul c (g m))) →
    O.le K.zero (pr K g l) ∧ O.le K.zero (pr K (fun m => K.add (g m) (τ m)) l) ∧
    O.le (pr K (fun m => K.add (g m) (τ m)) l) (K.mul (pw K (K.add K.one c) l.length) (pr K g l))
  | [], _ => ⟨h1, h1, R2aAbs.leq K O _ _ (K.one_mul K.one).symm⟩
  | m :: l, h => by
    obtain ⟨a, b, i⟩ := few h1 g τ c c0 t0 t4 l (fun x hx => h x (List.Mem.tail _ hx))
    obtain ⟨p, q⟩ := h m (List.Mem.head _)
    have s0 := nn_add K O _ _ p (t0 m)
    refine ⟨O.mul_nonneg _ _ p a, O.mul_nonneg _ _ s0 b, ?_⟩
    have e : O.le (K.add (g m) (τ m)) (K.mul (K.add K.one c) (g m)) :=
      of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (t4 m)) (to_sub K O _ _ q)) (by
        generalize fo K = w
        lib_ring)
    show O.le (K.mul (K.add (g m) (τ m)) (pr K (fun m => K.add (g m) (τ m)) l)) (K.mul (K.mul (pw K (K.add K.one c) l.length) (K.add K.one c)) (K.mul (g m) (pr K g l)))
    refine O.le_trans _ _ _ (mul2 K O _ _ _ _ s0 b e i) (R2aAbs.leq K O _ _ ?_)
    generalize pw K (K.add K.one c) l.length = u
    generalize pr K g l = v
    lib_ring

/-- **families of shells and low modes together** -/
theorem both (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (h T : Nat) (hT : h + h ≤ T) (f : Nat → Nat → List R)
    (fl : ∀ i j, (f i j).length ≤ 26 * ((j + 1) * (j + 1))) (fg : ∀ i j m, m ∈ f i j → BoxModes.Lg K O h j m) (J : Nat)
    (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) (M : Nat) (c : R) (c0 : O.le K.zero c) (l : List R)
    (hl : ∀ m, m ∈ l → O.le K.zero m ∧ O.le (fo K) (K.mul c (dt K m (T + T)))) :
    O.le (K.mul (pw K (cN K 3) M) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (l ++ al f J M)))
      (K.mul (K.mul (pw K (cN K 16) M) (pw K (K.add K.one c) l.length)) (pr K (fun m => dt K m (T + T)) (l ++ al f J M))) := by
  obtain ⟨z, a, b⟩ := fam K O h1 r hr r0 q hq q0 h T hT f fl fg J τ t0 t4 M
  obtain ⟨_, y, i⟩ := few K O h1 (fun m => dt K m (T + T)) τ c c0 t0 t4 l (fun m hm => ⟨dt_nn K O h1 m (hl m hm).1 (T + T), (hl m hm).2⟩)
  have p3 := pw_nn K O h1 (cN K 3) (SU2CharExp.cN_nn K O h1 3) M
  have m := mul2 K O _ _ _ _ y (O.mul_nonneg _ _ p3 (O.le_trans _ _ _ z a)) i b
  rw [pr_app, pr_app]
  refine of_cert K O _ _ _ (to_sub K O _ _ m) ?_
  generalize pr K (fun m => K.add (dt K m (T + T)) (τ m)) l = x1
  generalize pr K (fun m => K.add (dt K m (T + T)) (τ m)) (al f J M) = x2
  generalize pr K (fun m => dt K m (T + T)) l = x3
  generalize pr K (fun m => dt K m (T + T)) (al f J M) = x4
  generalize pw K (cN K 3) M = u
  generalize pw K (cN K 16) M = v
  generalize pw K (K.add K.one c) l.length = w
  lib_ring

end TwGroup
#print axioms TwGroup.pw_nn
#print axioms TwGroup.mul2
#print axioms TwGroup.fam
#print axioms TwGroup.few
#print axioms TwGroup.both
