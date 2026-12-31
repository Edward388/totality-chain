/-
  ym/TwMass — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 6): the masses of the modes of a periodic
  direction with a phase, from below, and the determinant ratio for any family of shells.
  The numbers s_k = 2 sin((2π k + θ)/(4h)), 0 ≤ θ ≤ π, k = 0, …, 2h: s_{k+2} = p s_{k+1} − s_k with p ≤ 2, s_k ≥ 0 for k < 2h, s_{2h} = − s_0 and
  s_0 ≤ s_{2h−1}.  Only these rules are used.
    chord    a concave sequence: (a + b) s_a ≥ b s_0 + a s_{a+b}
    left     h s_i ≥ i s_h for i ≤ h
    right    **(2h − 1) s_{2h−i} ≥ (2i − 1) s_h for 1 ≤ i ≤ h**
    mass     **so if s_h ≥ 1 both modes i and 2h − i have (4h)² s² ≥ 4 i²**, for every phase
    ratio_g  **if the shell j has at most 26 (j+1)² modes and each has h² m ≥ 4 (j+1)², then ∏ dt ≤ ∏ (dt + τ) and 3 ∏ (dt + τ) ≤ 16 ∏ dt for every
             chain of 2T ≥ 4h sites and all 0 ≤ τ ≤ 4**: ym/TwistDet without the special masses
  With mass and h replaced by 4h a chain of at least 16 h sites is allowed over transverse directions with phases.  The list of the shells of a box
  with phases is not written here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwistDet
import ym.R2aAbs

namespace TwMass

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## concave sequences -/

section
variable (s : Nat → R) (n : Nat) (hc : ∀ k, k + 2 ≤ n → O.le (K.add (s k) (s (k + 2))) (K.add (s (k + 1)) (s (k + 1))))

/-- the difference -/
def df (k : Nat) : R := K.add (s (k + 1)) (K.neg (s k))

include hc in
theorem df_dn (k : Nat) (h : k + 2 ≤ n) : O.le (df K s (k + 1)) (df K s k) := of_cert K O _ _ _ (to_sub K O _ _ (hc k h)) (by
  show K.add (K.add (s (k + 1)) (K.neg (s k))) (K.neg (K.add (s (k + 2)) (K.neg (s (k + 1))))) = _
  generalize s (k + 2) = z
  generalize s (k + 1) = y
  generalize s k = x
  lib_ring)

include hc in
theorem lo (k : Nat) (h : k + 1 ≤ n) : O.le (K.mul (cN K k) (df K s k)) (K.add (s k) (K.neg (s 0))) := by
  induction k with
  | zero => exact of_cert K O _ _ _ (O.le_refl K.zero) (by
      show K.add (K.add (s 0) (K.neg (s 0))) (K.neg (K.mul K.zero (df K s 0))) = K.zero
      lib_ring)
  | succ k i =>
    have a := to_sub K O _ _ (i (Nat.le_of_succ_le h))
    have b := to_sub K O _ _ (df_dn K O s n hc k h)
    have one : O.le K.zero K.one ∨ O.le K.one K.zero := O.le_total _ _
    have h1 : O.le K.zero K.one := by
      cases one with
      | inl g => exact g
      | inr g =>
        have t := to_sub K O _ _ g
        exact of_cert K O _ _ _ (O.mul_nonneg _ _ t t) (by lib_ring)
    have c := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (k + 1)) b
    refine of_cert K O _ _ _ (nn_add K O _ _ a c) ?_
    have ed : df K s k = K.add (s (k + 1)) (K.neg (s k)) := rfl
    have ec : cN K (k + 1) = K.add K.one (cN K k) := rfl
    rw [ed, ec]
    generalize df K s (k + 1) = d
    generalize s (k + 1) = y
    generalize s k = x
    generalize s 0 = z
    generalize cN K k = c
    lib_ring

include hc in
theorem hi (k : Nat) (hk : k + 1 ≤ n) : ∀ i, k + i + 1 ≤ n → O.le (df K s (k + i)) (df K s k) ∧ O.le (K.add (s (k + i + 1)) (K.neg (s k))) (K.mul (cN K (i + 1)) (df K s k))
  | 0, _ => ⟨O.le_refl _, R2aAbs.leq K O _ _ (by
      show df K s k = K.mul (K.add K.one K.zero) (df K s k)
      generalize df K s k = d
      lib_ring)⟩
  | i + 1, h => by
    obtain ⟨a, b⟩ := hi k hk i (Nat.le_of_succ_le h)
    have c := O.le_trans _ _ _ (df_dn K O s n hc (k + i) h) a
    refine ⟨c, of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ b) (to_sub K O _ _ c)) ?_⟩
    have ed : df K s (k + i + 1) = K.add (s (k + i + 1 + 1)) (K.neg (s (k + i + 1))) := rfl
    show K.add (K.mul (K.add K.one (cN K (i + 1))) (df K s k)) (K.neg (K.add (s (k + i + 1 + 1)) (K.neg (s k)))) =
      K.add (K.add (K.mul (cN K (i + 1)) (df K s k)) (K.neg (K.add (s (k + i + 1)) (K.neg (s k))))) (K.add (df K s k) (K.neg (df K s (k + i + 1))))
    rw [ed]
    generalize df K s k = d
    generalize s (k + i + 1 + 1) = y
    generalize s (k + i + 1) = x
    generalize s k = z
    generalize cN K (i + 1) = c
    lib_ring

include hc in
/-- **a concave sequence lies over its chords** -/
theorem chord (h1 : O.le K.zero K.one) (a b : Nat) (e : a + b = n) : O.le (K.add (K.mul (cN K b) (s 0)) (K.mul (cN K a) (s n))) (K.mul (K.add (cN K a) (cN K b)) (s a)) := by
  cases b with
  | zero =>
    have e' : a = n := e
    rw [e']
    exact R2aAbs.leq K O _ _ (by
      show K.add (K.mul K.zero (s 0)) (K.mul (cN K n) (s n)) = K.mul (K.add (cN K n) K.zero) (s n)
      generalize s n = x
      lib_ring)
  | succ b =>
    have ha : a + 1 ≤ n := by
      rw [← e]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le b)) a
    have u := to_sub K O _ _ (lo K O s n hc a ha)
    have v := to_sub K O _ _ (hi K O s n hc a ha b (Nat.le_of_eq e)).2
    have en : s (a + b + 1) = s n := congrArg s e
    rw [en] at v
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (b + 1)) u) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 a) v)) ?_
    generalize df K s a = d
    generalize cN K (b + 1) = y
    generalize cN K a = x
    lib_ring
end

/-! ## the numbers of a direction with a phase -/

section
variable (p : R) (s : Nat → R) (hs : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k))) (hp : O.le p (tw K)) (h : Nat)
  (sn : ∀ k, k < h + h → O.le K.zero (s k)) (se : s (h + h) = K.neg (s 0)) (h1 : O.le K.zero K.one)

include hs hp sn in
theorem conc (k : Nat) (hk : k + 2 ≤ h + h) : O.le (K.add (s k) (s (k + 2))) (K.add (s (k + 1)) (s (k + 1))) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hp) (sn (k + 1) hk)) ?_
  rw [hs k]
  unfold tw
  generalize s (k + 1) = y
  generalize s k = x
  lib_ring

include hs hp sn h1 in
/-- **the first half** -/
theorem left (h0 : 0 < h) (i j : Nat) (e : i + j = h) : O.le (K.mul (cN K i) (s h)) (K.mul (cN K h) (s i)) := by
  have c := chord K O s h (fun k hk => conc K O p s hs hp h sn k (Nat.le_trans hk (Nat.le_add_right h h))) h1 i j e
  have z := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 j) (sn 0 (Nat.lt_of_lt_of_le h0 (Nat.le_add_right h h)))
  have en : cN K h = K.add (cN K i) (cN K j) := by
    rw [← e]
    exact cN_add K i j
  rw [en]
  exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ c) z) (by
    generalize cN K i = x
    generalize cN K j = y
    lib_ring)

include hs hp sn se h1 in
/-- **the second half**: the mode h + a = 2h − (b + 1) -/
theorem right (a b : Nat) (e : a + (b + 1) = h) (sl : O.le (s 0) (s (h + (a + b)))) :
    O.le (K.mul (K.add K.one (K.add (cN K b) (cN K b))) (s h)) (K.mul (K.add K.one (K.add (K.add (cN K a) (cN K b)) (K.add (cN K a) (cN K b)))) (s (h + a))) := by
  have cc : ∀ n, n ≤ h → ∀ k, k + 2 ≤ n → O.le (K.add (s (h + k)) (s (h + (k + 2)))) (K.add (s (h + (k + 1))) (s (h + (k + 1)))) := fun n hn k hk =>
    conc K O p s hs hp h sn (h + k) (Nat.add_le_add_left (Nat.le_trans hk hn) h)
  have c1 := to_sub K O _ _ (chord K O (fun k => s (h + k)) h (cc h (Nat.le_refl h)) h1 a (b + 1) e)
  have c2 := to_sub K O _ _ (chord K O (fun k => s (h + k)) (a + b) (cc (a + b) (by
    rw [← e]
    exact Nat.le_succ (a + b))) h1 a b rfl)
  have c3 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 a) (to_sub K O _ _ sl)
  have c1' : O.le K.zero (K.add (K.mul (K.add (cN K a) (K.add K.one (cN K b))) (s (h + a))) (K.neg (K.add (K.mul (K.add K.one (cN K b)) (s h)) (K.mul (cN K a) (s (h + h)))))) := c1
  rw [se] at c1'
  have c2' : O.le K.zero (K.add (K.mul (K.add (cN K a) (cN K b)) (s (h + a))) (K.neg (K.add (K.mul (cN K b) (s h)) (K.mul (cN K a) (s (h + (a + b))))))) := c2
  refine of_cert K O _ _ _ (nn_add K O _ _ c1' (nn_add K O _ _ c2' c3)) ?_
  generalize s (h + (a + b)) = x1
  generalize s (h + a) = x2
  generalize s h = x3
  generalize s 0 = x4
  generalize cN K a = x
  generalize cN K b = y
  lib_ring

/-- a number with n s ≥ i t, t ≥ 1 -/
theorem sq_up (n i s t : R) (i0 : O.le K.zero i) (t1 : O.le K.one t) (e : O.le (K.mul i t) (K.mul n s)) :
    O.le (K.mul i i) (K.mul (K.mul n n) (K.mul s s)) := by
  have a : O.le i (K.mul n s) := O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ t1)) (by lib_ring)) e
  have b := O.le_trans _ _ _ i0 a
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ a)) (O.mul_nonneg _ _ b (to_sub K O _ _ a))) (by lib_ring)

include hs hp sn se h1 in
/-- **the masses of the two modes with the number i = b + 1** -/
theorem mass (top : O.le K.one (s h)) (a b : Nat) (e : a + (b + 1) = h) (sl : O.le (s 0) (s (h + (a + b)))) :
    O.le (K.mul (fo K) (K.mul (cN K (b + 1)) (cN K (b + 1)))) (K.mul (K.mul (cN K (h + h + (h + h))) (cN K (h + h + (h + h)))) (K.mul (s (b + 1)) (s (b + 1)))) ∧
    O.le (K.mul (fo K) (K.mul (cN K (b + 1)) (cN K (b + 1)))) (K.mul (K.mul (cN K (h + h + (h + h))) (cN K (h + h + (h + h)))) (K.mul (s (h + a)) (s (h + a)))) := by
  have h0 : 0 < h := by
    rw [← e]
    exact Nat.succ_pos (a + b)
  have b0 := SU2CharExp.cN_nn K O h1 (b + 1)
  have hn := SU2CharExp.cN_nn K O h1 h
  have t0 := O.le_trans _ _ _ h1 top
  have eh : cN K h = K.add (cN K a) (cN K (b + 1)) := by
    rw [← e]
    exact cN_add K a (b + 1)
  have e4 : cN K (h + h + (h + h)) = K.add (K.add (cN K h) (cN K h)) (K.add (cN K h) (cN K h)) := by
    rw [cN_add, cN_add]
  have l := left K O p s hs hp h sn h1 h0 (b + 1) a ((Nat.add_comm (b + 1) a).trans e)
  have r := right K O p s hs hp h sn se h1 a b e sl
  have pa : O.le K.zero (s (h + a)) := sn (h + a) (Nat.add_lt_add_left (by
    rw [← e]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos b)) h)
  have pb := SU2CharExp.cN_nn K O h1 b
  -- 2 h s ≥ i s_h
  have r' : O.le (K.mul (cN K (b + 1)) (s h)) (K.mul (K.add (cN K h) (cN K h)) (s (h + a))) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ r) (nn_add K O _ _ (O.mul_nonneg _ _ pb t0) pa)) ?_
    rw [eh]
    show K.add (K.mul (K.add (K.add (cN K a) (K.add K.one (cN K b))) (K.add (cN K a) (K.add K.one (cN K b)))) (s (h + a))) (K.neg (K.mul (K.add K.one (cN K b)) (s h))) = _
    generalize s (h + a) = x2
    generalize s h = x3
    generalize cN K a = x
    generalize cN K b = y
    lib_ring
  have q2 := to_sub K O _ _ (sq_up K O _ _ _ _ b0 top r')
  have q1 := to_sub K O _ _ (sq_up K O _ _ _ _ b0 top l)
  have z1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hn hn) (TwistGap.sq0 K O (s (b + 1)))
  rw [e4]
  constructor
  · have z2 := nn_add K O _ _ z1 z1
    have z4 := nn_add K O _ _ z2 z2
    have q3 := nn_add K O _ _ q1 q1
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ q3 q3) (nn_add K O _ _ z4 (nn_add K O _ _ z4 z4))) ?_
    unfold fo tw
    generalize cN K (b + 1) = y
    generalize cN K h = x
    generalize s (b + 1) = z
    lib_ring
  · have q3 := nn_add K O _ _ q2 q2
    refine of_cert K O _ _ _ (nn_add K O _ _ q3 q3) ?_
    unfold fo tw
    generalize cN K (b + 1) = y
    generalize cN K h = x
    generalize s (h + a) = z
    lib_ring
end

/-! ## the ratio for any shells -/

/-- **the determinants with and without a phase round the chain** -/
theorem ratio_g (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (h T : Nat) (hT : h + h ≤ T) (f : Nat → List R)
    (fl : ∀ j, (f j).length ≤ 26 * ((j + 1) * (j + 1))) (fg : ∀ j m, m ∈ f j → BoxModes.Lg K O h j m) (J : Nat)
    (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) :
    O.le (pr K (fun m => dt K m (T + T)) (flat f J)) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat f J)) ∧
    O.le (K.mul (cN K 3) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat f J))) (K.mul (cN K 16) (pr K (fun m => dt K m (T + T)) (flat f J))) := by
  obtain ⟨i, ei⟩ := BoxModes.exi h T (Nat.le_trans (Nat.le_add_right h h) hT)
  have M : ∀ m, m ∈ flat f J → O.le K.one (dt K m (T + T)) := mem_flat f (fun m => O.le K.one (dt K m (T + T))) (fun j a ha =>
    TwistDet.dt_one K O h1 h j a (fg j a ha) (T + T) (i + T) (by rw [← ei, Nat.add_assoc])) J
  have D0 : ∀ m, m ∈ flat f J → O.le K.zero (dt K m (T + T)) := fun m hm => O.le_trans _ _ _ h1 (M m hm)
  refine ⟨TwistDet.pr_le K O h1 _ _ _ (fun m hm => ⟨D0 m hm, of_cert K O _ _ _ (t0 m) (by
    generalize dt K m (T + T) = x
    generalize τ m = y
    lib_ring)⟩), ?_⟩
  have D1 := TwistDet.pr_ge K O h1 (fun m => dt K m (T + T)) (flat f J) M
  have L := box K O h1 r hr r0 q hq q0 h T hT f fl fg J
  have P := TwistDet.pr_le K O h1 (fun m => K.mul (dt K m (T + T)) (K.add (dt K m (T + T)) (τ m))) (fun m => dt K m (T + T + (T + T))) (flat f J) (fun m hm => by
    have d := D0 m hm
    refine ⟨O.mul_nonneg _ _ d (nn_add K O _ _ d (t0 m)), ?_⟩
    show O.le (K.mul (dt K m (T + T)) (K.add (dt K m (T + T)) (τ m))) (dt K m (T + T + (T + T)))
    rw [dt_dbl K m (T + T)]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ d (to_sub K O _ _ (t4 m))) ?_
    generalize dt K m (T + T) = x
    generalize τ m = y
    lib_ring)
  rw [BoxModes.pr_mul K (fun m => dt K m (T + T)) (fun m => K.add (dt K m (T + T)) (τ m)) (fun m => K.mul (dt K m (T + T)) (K.add (dt K m (T + T)) (τ m))) (fun _ => rfl)] at P
  have P3 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (to_sub K O _ _ P)
  refine TwistDet.can K O _ _ _ D1 (of_cert K O _ _ _ (nn_add K O _ _ P3 (to_sub K O _ _ L)) ?_)
  generalize pr K (fun m => dt K m (T + T)) (flat f J) = x
  generalize pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat f J) = y
  generalize pr K (fun m => dt K m (T + T + (T + T))) (flat f J) = z
  generalize cN K 3 = a
  generalize cN K 16 = b
  lib_ring

end TwMass
#print axioms TwMass.df_dn
#print axioms TwMass.lo
#print axioms TwMass.hi
#print axioms TwMass.chord
#print axioms TwMass.conc
#print axioms TwMass.left
#print axioms TwMass.right
#print axioms TwMass.sq_up
#print axioms TwMass.mass
#print axioms TwMass.ratio_g
