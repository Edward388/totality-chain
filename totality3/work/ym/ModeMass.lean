/-
  ym/ModeMass — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 9): the masses of the modes of a periodic box from
  below, and the Gaussian loss of a box with such masses.
  On a circle with 2h sites the mode k has the mass 2 − 2cos(πk/h) = s_k², s_k = 2 sin(πk/2h).  Only the recursion is used here:
  s_0 = 0, s_{k+2} = p s_{k+1} − s_k with p ≤ 2, s_k ≥ 0 for k ≤ h, s_h = 2 (p = 2cos(π/2h); that such p exists is not proved here).
    mass_eq   s_k² = 2 − c_k with c the traces of ym/GaussLoss for x = p² − 2, when s_1² = 4 − p²
    chord     a sequence with this recursion lies above its chord:  k s_h ≤ h s_k for k ≤ h
    mass_low  **h² s_k² ≥ 4 k²**
    excess    if h² m ≥ 4 J² and T ≥ 2h, the excess of the mode at the time 2T is at most q / J⁴, 64 q = 1
    box       **3 ∏ dt(2T') ≤ 16 (∏ dt(T'))², T' = 2T, for shells j = 1, 2, … of at most 26 j² modes with h² m ≥ 4 j²**, for every h and
              every number of shells: the squared Gaussian loss is at most 16/3 when the time is at least twice the side
  The assignment of the modes of the box to the shells is not in this file.  Over every ordered commutative ring.
  Lean 4 core only, no axioms.
-/
import ym.GaussSum

namespace ModeMass

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

section
variable (p : R) (s : Nat → R) (s0 : s 0 = K.zero) (hs : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k)))

include s0 hs in
theorem inv_s : ∀ k, K.add (K.add (K.mul (s k) (s k)) (K.mul (s (k + 1)) (s (k + 1)))) (K.neg (K.mul p (K.mul (s k) (s (k + 1))))) = K.mul (s 1) (s 1)
  | 0 => by
    show K.add (K.add (K.mul (s 0) (s 0)) (K.mul (s 1) (s 1))) (K.neg (K.mul p (K.mul (s 0) (s 1)))) = _
    rw [s0]
    generalize s 1 = a
    lib_ring
  | k + 1 => by
    rw [← inv_s k, hs k]
    generalize s (k + 1) = b
    generalize s k = a
    lib_ring

include s0 hs in
theorem mass_eq (h1 : K.mul (s 1) (s 1) = K.add (fo K) (K.neg (K.mul p p))) : ∀ k,
    K.mul (s k) (s k) = K.add (tw K) (K.neg (ch K (K.add (K.mul p p) (K.neg (tw K))) k)) ∧
    K.mul (s (k + 1)) (s (k + 1)) = K.add (tw K) (K.neg (ch K (K.add (K.mul p p) (K.neg (tw K))) (k + 1)))
  | 0 => by
    constructor
    · rw [s0]
      show K.mul K.zero K.zero = K.add (tw K) (K.neg (tw K))
      generalize tw K = t
      lib_ring
    · show K.mul (s 1) (s 1) = K.add (tw K) (K.neg (K.add (K.mul p p) (K.neg (tw K))))
      rw [h1]
      unfold fo
      generalize tw K = t
      lib_ring
  | k + 1 => by
    obtain ⟨a, b⟩ := mass_eq h1 k
    refine ⟨b, ?_⟩
    have i := inv_s K p s s0 hs k
    have e : K.mul (s (k + 2)) (s (k + 2)) = K.add (K.add (K.mul (K.add (K.mul p p) (K.neg (tw K))) (K.mul (s (k + 1)) (s (k + 1)))) (K.neg (K.mul (s k) (s k))))
        (K.mul (tw K) (K.add (K.add (K.mul (s k) (s k)) (K.mul (s (k + 1)) (s (k + 1)))) (K.neg (K.mul p (K.mul (s k) (s (k + 1))))))) := by
      rw [hs k]
      generalize s (k + 1) = v
      generalize s k = u
      unfold tw
      lib_ring
    rw [e, i, h1, a, b]
    show _ = K.add (tw K) (K.neg (K.add (K.mul (K.add (K.mul p p) (K.neg (tw K))) (ch K (K.add (K.mul p p) (K.neg (tw K))) (k + 1))) (K.neg (ch K (K.add (K.mul p p) (K.neg (tw K))) k))))
    generalize ch K (K.add (K.mul p p) (K.neg (tw K))) (k + 1) = v
    generalize ch K (K.add (K.mul p p) (K.neg (tw K))) k = u
    unfold fo tw
    lib_ring

variable (O : ORing K) (hp : O.le p (tw K)) (h : Nat) (sn : ∀ k, k ≤ h → O.le K.zero (s k))

def df1 (k : Nat) : R := K.add (s (k + 1)) (K.neg (s k))

include hs hp sn in
theorem df_step (k : Nat) (hk : k + 1 ≤ h) : O.le (df1 K s (k + 1)) (df1 K s k) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hp) (sn (k + 1) hk)) ?_
  show K.add (K.add (s (k + 1)) (K.neg (s k))) (K.neg (K.add (s (k + 2)) (K.neg (s (k + 1))))) = _
  rw [hs k]
  generalize s (k + 1) = b
  generalize s k = a
  unfold tw
  lib_ring

include hs hp sn in
theorem df_anti (k : Nat) : ∀ i, k + i ≤ h → O.le (df1 K s (k + i)) (df1 K s k)
  | 0, _ => O.le_refl _
  | i + 1, hi => O.le_trans _ _ _ (df_step K p s hs O hp h sn (k + i) hi) (df_anti k i (Nat.le_of_succ_le hi))

include s0 hs hp sn in
theorem below (h1 : O.le K.zero K.one) : ∀ k, k ≤ h → O.le (K.mul (cN K k) (df1 K s k)) (s k)
  | 0, _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    rw [s0]
    show K.add K.zero (K.neg (K.mul K.zero (df1 K s 0))) = K.zero
    generalize df1 K s 0 = d
    lib_ring)
  | k + 1, hk => by
    have i := to_sub K O _ _ (below h1 k (Nat.le_of_succ_le hk))
    have d := to_sub K O _ _ (df_step K p s hs O hp h sn k hk)
    have m := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (k + 1)) d
    refine of_cert K O _ _ _ (nn_add K O _ _ i m) ?_
    show K.add (s (k + 1)) (K.neg (K.mul (K.add K.one (cN K k)) (df1 K s (k + 1)))) =
      K.add (K.add (s k) (K.neg (K.mul (cN K k) (K.add (s (k + 1)) (K.neg (s k)))))) (K.mul (K.add K.one (cN K k)) (K.add (K.add (s (k + 1)) (K.neg (s k))) (K.neg (df1 K s (k + 1)))))
    generalize df1 K s (k + 1) = e
    generalize s (k + 1) = b
    generalize s k = a
    generalize cN K k = n
    lib_ring

include hs hp sn in
theorem above (k : Nat) : ∀ i, k + i ≤ h → O.le (s (k + i)) (K.add (s k) (K.mul (cN K i) (df1 K s k)))
  | 0, _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.add (s k) (K.mul K.zero (df1 K s k))) (K.neg (s k)) = K.zero
    generalize df1 K s k = d
    lib_ring)
  | i + 1, hi => by
    have a := to_sub K O _ _ (above k i (Nat.le_of_succ_le hi))
    have b := to_sub K O _ _ (df_anti K p s hs O hp h sn k i (Nat.le_of_succ_le hi))
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    show K.add (K.add (s k) (K.mul (K.add K.one (cN K i)) (df1 K s k))) (K.neg (s (k + i + 1))) =
      K.add (K.add (K.add (s k) (K.mul (cN K i) (df1 K s k))) (K.neg (s (k + i)))) (K.add (df1 K s k) (K.neg (K.add (s (k + i + 1)) (K.neg (s (k + i))))))
    generalize df1 K s k = d
    generalize s (k + i + 1) = u
    generalize s (k + i) = v
    generalize s k = a
    generalize cN K i = n
    lib_ring

include s0 hs hp sn in
/-- **the sequence lies above its chord** -/
theorem chord (h1 : O.le K.zero K.one) (k i : Nat) (e : k + i = h) : O.le (K.mul (cN K k) (s h)) (K.mul (cN K h) (s k)) := by
  have a := to_sub K O _ _ (above K p s hs O hp h sn k i (Nat.le_of_eq e))
  have b := to_sub K O _ _ (below K p s s0 hs O hp h sn h1 k (by
    rw [← e]
    exact Nat.le_add_right _ _))
  have N := SU2CharExp.cN_nn K O h1
  have c := nn_add K O _ _ (O.mul_nonneg _ _ (N k) a) (O.mul_nonneg _ _ (N i) b)
  rw [← e, SU2Char.cN_add K k i]
  refine of_cert K O _ _ _ c ?_
  generalize df1 K s k = d
  generalize s (k + i) = u
  generalize s k = v
  generalize cN K i = n
  generalize cN K k = l
  lib_ring

include s0 hs hp sn in
/-- **the mass from below** -/
theorem mass_low (h1 : O.le K.zero K.one) (top : s h = tw K) (k i : Nat) (e : k + i = h) :
    O.le (K.mul (fo K) (K.mul (cN K k) (cN K k))) (K.mul (K.mul (cN K h) (cN K h)) (K.mul (s k) (s k))) := by
  have c := chord K p s s0 hs O hp h sn h1 k i e
  rw [top] at c
  have N := SU2CharExp.cN_nn K O h1
  have t : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have x := O.mul_nonneg _ _ (N k) t
  have y := O.mul_nonneg _ _ (N h) (sn k (by
    rw [← e]
    exact Nat.le_add_right _ _))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ c) (nn_add K O _ _ y x)) ?_
  generalize s k = v
  generalize cN K h = n
  generalize cN K k = l
  unfold fo tw
  lib_ring

end

variable (O : ORing K)

/-- **the excess of a mode** -/
theorem excess (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) (h T J : Nat) (hT : h + h ≤ T) (low : O.le (K.mul (fo K) (K.mul (cN K J) (cN K J))) (K.mul (K.mul (cN K h) (cN K h)) m))
    (r q : R) (hr : K.mul (cN K J) r = K.one) (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (r0 : O.le K.zero r) (q0 : O.le K.zero q) :
    O.le (fo K) (K.mul (K.mul q (K.mul (K.mul r r) (K.mul r r))) (dt K m (T + T))) := by
  have N := SU2CharExp.cN_nn K O h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have a := dt_four K O h1 m hm T
  -- T² m ≥ 4 h² m ≥ 16 J²
  have b : O.le (K.mul (fo K) (K.mul (fo K) (K.mul (cN K J) (cN K J)))) (K.mul (K.mul (cN K T) (cN K T)) m) := by
    have t := to_sub K O _ _ (SU2CharExp.cN_mono K O h1 _ _ hT)
    rw [SU2Char.cN_add K h h] at t
    have u := O.mul_nonneg _ _ (O.mul_nonneg _ _ t (nn_add K O _ _ (N T) (nn_add K O _ _ (N h) (N h)))) hm
    have w := O.mul_nonneg _ _ f0 (to_sub K O _ _ low)
    refine of_cert K O _ _ _ (nn_add K O _ _ u w) ?_
    generalize cN K T = x
    generalize cN K h = y
    generalize cN K J = z
    unfold fo tw
    lib_ring
  have g := O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ (N J) (N J)))
  have B := to_sub K O _ _ b
  have A := to_sub K O _ _ a
  have rr := O.mul_nonneg _ _ q0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ r0 r0) (O.mul_nonneg _ _ r0 r0))
  generalize K.mul (K.mul (cN K T) (cN K T)) m = u at A B
  have c := O.mul_nonneg _ _ rr (nn_add K O _ _ A (O.mul_nonneg _ _ B (nn_add K O _ _ (nn_add K O _ _ B g) g)))
  refine of_cert K O _ _ _ c ?_
  -- the value at the lower bound is 4
  have e : fo K = K.mul (K.mul (fo K) (K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q)) (K.mul (K.mul (K.mul (cN K J) r) (K.mul (cN K J) r)) (K.mul (K.mul (cN K J) r) (K.mul (cN K J) r))) := by
    rw [hr, hq]
    generalize fo K = f
    lib_ring
  have e2 : K.add (K.mul (K.mul q (K.mul (K.mul r r) (K.mul r r))) (dt K m (T + T))) (K.neg (fo K)) =
      K.add (K.mul (K.mul q (K.mul (K.mul r r) (K.mul r r))) (dt K m (T + T)))
        (K.neg (K.mul (K.mul (fo K) (K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q)) (K.mul (K.mul (K.mul (cN K J) r) (K.mul (cN K J) r)) (K.mul (K.mul (cN K J) r) (K.mul (cN K J) r))))) :=
    congrArg (fun t => K.add (K.mul (K.mul q (K.mul (K.mul r r) (K.mul r r))) (dt K m (T + T))) (K.neg t)) e
  rw [e2]
  generalize dt K m (T + T) = d
  generalize cN K J = j
  generalize fo K = f
  lib_ring

/-! ## lists of masses -/

def mp {A B : Type} (g : A → B) : List A → List B
  | [] => []
  | a :: l => g a :: mp g l

theorem len_mp {A B : Type} (g : A → B) : ∀ l : List A, (mp g l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mp g l)

theorem mem_mp {A B : Type} (g : A → B) (P : B → Prop) : ∀ l : List A, (∀ a, a ∈ l → P (g a)) → ∀ b, b ∈ mp g l → P b
  | [], _, _, m => nomatch m
  | a :: l, h, b, m => by
    cases m with
    | head => exact h a (List.Mem.head _)
    | tail _ m' => exact mem_mp g P l (fun c hc => h c (List.Mem.tail _ hc)) b m'

theorem pr_app {A : Type} (g : A → R) (l' : List A) : ∀ l : List A, pr K g (l ++ l') = K.mul (pr K g l) (pr K g l')
  | [] => (K.one_mul _).symm
  | a :: l => by
    show K.mul (g a) (pr K g (l ++ l')) = K.mul (K.mul (g a) (pr K g l)) (pr K g l')
    rw [pr_app g l' l]
    lib_ring

theorem pr_mp {A B : Type} (φ : A → B) (g : B → R) : ∀ l : List A, pr K g (mp φ l) = pr K (fun a => g (φ a)) l
  | [] => rfl
  | a :: l => congrArg (K.mul (g (φ a))) (pr_mp φ g l)

theorem pr_flat (f : Nat → List R) (e : Nat → R) (g : R → R) : ∀ J, pr K (fun a : R × R => g a.1) (flat (fun j => mp (fun m => (m, e j)) (f j)) J) = pr K g (flat f J)
  | 0 => rfl
  | J + 1 => by
    show pr K (fun a : R × R => g a.1) (mp (fun m => (m, e J)) (f J) ++ flat (fun j => mp (fun m => (m, e j)) (f j)) J) = pr K g (f J ++ flat f J)
    rw [pr_app, pr_app, pr_flat f e g J, pr_mp]

/-- **the Gaussian loss of a box** -/
theorem box (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (h T : Nat) (hT : h + h ≤ T) (f : Nat → List R)
    (hn : ∀ j, (f j).length ≤ 26 * ((j + 1) * (j + 1)))
    (hm : ∀ j m, m ∈ f j → O.le K.zero m ∧ O.le (K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1)))) (K.mul (K.mul (cN K h) (cN K h)) m)) (J : Nat) :
    O.le (K.mul (cN K 3) (pr K (fun m => dt K m (T + T + (T + T))) (flat f J)))
      (K.mul (cN K 16) (K.mul (pr K (fun m => dt K m (T + T)) (flat f J)) (pr K (fun m => dt K m (T + T)) (flat f J)))) := by
  have e52 : K.mul (cN K 16) (K.mul (cN K 52) q) = cN K 13 := by
    have e : K.mul (cN K 16) (K.mul (cN K 52) q) = K.mul (cN K 13) (K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q) := by
      rw [show (52 : Nat) = 13 * 4 from rfl, show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul K 13 4, SU2CharExp.cN_mul K 4 4]
      have f4 : cN K 4 = fo K := by
        show K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) = _
        unfold fo tw
        lib_ring
      rw [f4]
      generalize cN K 13 = x
      generalize fo K = y
      lib_ring
    rw [e, hq, K.mul_comm, K.one_mul]
  have e16 : cN K 16 = K.add (cN K 13) (cN K 3) := SU2Char.cN_add K 13 3
  have N := SU2CharExp.cN_nn K O h1
  -- 52 q ≤ 1, since 1 − 52 q = 12 q
  have c1 : O.le (K.mul (cN K 52) q) K.one := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (N 12) q0) ?_
    have e : K.one = K.mul (cN K 64) q := by
      rw [← hq, show (64 : Nat) = 4 * (4 * 4) from rfl, SU2CharExp.cN_mul K 4 (4 * 4), SU2CharExp.cN_mul K 4 4]
      have f4 : cN K 4 = fo K := by
        show K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) = _
        unfold fo tw
        lib_ring
      rw [f4]
    have e' : K.add K.one (K.neg (K.mul (cN K 52) q)) = K.add (K.mul (cN K 64) q) (K.neg (K.mul (cN K 52) q)) := congrArg (fun t => K.add t (K.neg (K.mul (cN K 52) q))) e
    rw [e', show (64 : Nat) = 52 + 12 from rfl, SU2Char.cN_add K 52 12]
    generalize cN K 52 = x
    generalize cN K 12 = y
    lib_ring
  have u := uni K O r hr r0 h1 (T + T) q q0 c1 (fun j => mp (fun m => (m, K.mul q (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) (f j))
    (fun j => by
      rw [len_mp]
      exact hn j)
    (fun j => mem_mp _ (fun a : R × R => O.le K.zero a.1 ∧ O.le K.zero a.2 ∧ O.le (fo K) (K.mul a.2 (dt K a.1 (T + T)))) (f j) (fun m hh =>
      ⟨(hm j m hh).1, O.mul_nonneg _ _ q0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (r0 j) (r0 j)) (O.mul_nonneg _ _ (r0 j) (r0 j))),
        excess K O h1 m (hm j m hh).1 h T (j + 1) hT (hm j m hh).2 (r j) q (hr j) hq (r0 j) q0⟩))
    (fun j => mem_mp _ (fun a : R × R => O.le a.2 (K.mul q (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) (f j) (fun _ _ => O.le_refl _)) J
  rw [pr_flat K f (fun j => K.mul q (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j)))) (fun m => dt K m (T + T + (T + T))) J,
    pr_flat K f (fun j => K.mul q (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j)))) (fun m => dt K m (T + T)) J] at u
  have w := O.mul_nonneg _ _ (N 16) (to_sub K O _ _ u)
  generalize pr K (fun m => dt K m (T + T + (T + T))) (flat f J) = X at w ⊢
  generalize pr K (fun m => dt K m (T + T)) (flat f J) = Y at w ⊢
  refine of_cert K O _ _ _ w ?_
  have s : K.mul (cN K 16) (K.add (K.mul Y Y) (K.neg (K.mul (K.add K.one (K.neg (K.mul (cN K 52) q))) X))) =
      K.add (K.add (K.mul (cN K 16) (K.mul Y Y)) (K.neg (K.mul (cN K 16) X))) (K.mul (K.mul (cN K 16) (K.mul (cN K 52) q)) X) := by
    generalize cN K 16 = a
    generalize cN K 52 = b
    lib_ring
  rw [s, e52, e16]
  generalize cN K 13 = a
  generalize cN K 3 = b
  lib_ring

end ModeMass

#print axioms ModeMass.mass_eq
#print axioms ModeMass.chord
#print axioms ModeMass.mass_low
#print axioms ModeMass.excess
#print axioms ModeMass.box
