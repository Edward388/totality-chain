/-
  ym/TwShell — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 7): the modes of a box of side 2h with a phase
  in each of the three transverse directions, sorted into shells, and the ratio of the determinants round the chain.
  In one direction the index runs over 0, …, 2h − 1; the shell j ≥ 1 has the indices j and 2h − j (h once), the index 0 stands alone.  A mode is a
  triple (a, b, c) with the mass A_a² + B_b² + C_c², where A, B, C are the numbers of ym/TwMass for the three phases.
    len_sh   the shell j + 1 has at most 26 (j+1)² modes
    cube_eq  **a product over all (2h)³ modes = the factor of (0,0,0) times the product over the shells**
    low      every mode of the shell j + 1 has a mass large enough for ym/TwMass.ratio_g
    ratio    **∏ dt ≤ ∏ (dt + τ) and 3 ∏ (dt + τ) ≤ 16 ∏ dt over all modes other than (0,0,0)**, for any three phases in [0, π], every h and
             every chain of 2T sites with T ≥ 8h
  The mode (0,0,0) is left out: its mass may be 0.  That the numbers A, B, C exist in the ring is a hypothesis.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwMass

namespace TwShell

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open BoxModes (tri mem_tri ln len_tri t1 t2 t3 exi)
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

/-! ## the two indices of a shell -/

/-- n − j -/
def sb : Nat → Nat → Nat
  | n, 0 => n
  | 0, _ + 1 => 0
  | n + 1, j + 1 => sb n j

theorem sb_eq (m : Nat) : ∀ j, sb (m + j) j = m
  | 0 => by cases m <;> rfl
  | j + 1 => sb_eq m j

/-- the indices j and 2h − j -/
def en2 (h j : Nat) : List Nat := match Nat.beq j h with
  | true => [j]
  | false => [j, sb (h + h) j]

theorem len_en2 (h j : Nat) : (en2 h j).length ≤ 2 := by
  unfold en2
  cases Nat.beq j h with
  | true => exact Nat.le_succ 1
  | false => exact Nat.le_refl 2

theorem mem_en2 (h j : Nat) : ∀ a, a ∈ en2 h j → a = j ∨ a = sb (h + h) j := by
  unfold en2
  cases Nat.beq j h with
  | true =>
    intro a m
    cases m with
    | head => exact Or.inl rfl
    | tail _ m => exact nomatch m
  | false =>
    intro a m
    cases m with
    | head => exact Or.inl rfl
    | tail _ m =>
      cases m with
      | head => exact Or.inr rfl
      | tail _ m => exact nomatch m

/-! ## shells of triples for any lists of indices -/

section
variable (e : Nat → List Nat) (le : ∀ j, (e j).length ≤ 2)

def up : Nat → List Nat
  | 0 => [0]
  | j + 1 => up j ++ e (j + 1)

include le in
theorem len_up : ∀ j, (up e j).length ≤ 2 * j + 1
  | 0 => Nat.le_refl 1
  | j + 1 => by
    show (up e j ++ e (j + 1)).length ≤ _
    rw [ln]
    exact Nat.le_trans (Nat.add_le_add (len_up j) (le (j + 1))) (Nat.le_of_eq (by lib_nat))

variable {B : Type} (F : Nat → Nat → Nat → B)

/-- the triples whose largest shell is j + 1 -/
def sh (j : Nat) : List B := tri F (e (j + 1)) (up e (j + 1)) (up e (j + 1)) ++ (tri F (up e j) (e (j + 1)) (up e (j + 1)) ++ tri F (up e j) (up e j) (e (j + 1)))

include le in
theorem len_sh (j : Nat) : (sh e F j).length ≤ 26 * ((j + 1) * (j + 1)) := by
  unfold sh
  rw [ln, ln, len_tri, len_tri, len_tri]
  have q0 := le (j + 1)
  have u := len_up e le j
  have w := len_up e le (j + 1)
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul q0 (Nat.mul_le_mul w w)) (Nat.add_le_add (Nat.mul_le_mul u (Nat.mul_le_mul q0 w)) (Nat.mul_le_mul u (Nat.mul_le_mul u q0)))) ?_
  have q : 26 * ((j + 1) * (j + 1)) = 2 * ((2 * (j + 1) + 1) * (2 * (j + 1) + 1)) + ((2 * j + 1) * (2 * (2 * (j + 1) + 1)) + (2 * j + 1) * ((2 * j + 1) * 2)) + (2 * (j * j) + 4 * j) := by lib_nat
  rw [q]
  exact Nat.le_add_right _ _

/-- **all modes as shells** -/
theorem cube_eq (g : B → R) : ∀ J, pr K g (tri F (up e J) (up e J) (up e J)) = K.mul (g (F 0 0 0)) (pr K g (flat (sh e F) J))
  | 0 => rfl
  | J + 1 => by
    show pr K g (tri F (up e J ++ e (J + 1)) (up e (J + 1)) (up e (J + 1))) = K.mul (g (F 0 0 0)) (pr K g (sh e F J ++ flat (sh e F) J))
    rw [t1]
    have a : pr K g (tri F (up e J) (up e (J + 1)) (up e (J + 1))) = K.mul (pr K g (tri F (up e J) (up e J) (up e (J + 1)))) (pr K g (tri F (up e J) (e (J + 1)) (up e (J + 1)))) :=
      t2 K F g (up e J) (up e J) (e (J + 1)) (up e (J + 1))
    have b : pr K g (tri F (up e J) (up e J) (up e (J + 1))) = K.mul (pr K g (tri F (up e J) (up e J) (up e J))) (pr K g (tri F (up e J) (up e J) (e (J + 1)))) :=
      t3 K F g (up e J) (up e J) (up e J) (e (J + 1))
    rw [a, b, cube_eq g J, pr_app]
    unfold sh
    rw [pr_app, pr_app]
    lib_ring

/-- the shells up to h, and nothing after -/
def shc (h j : Nat) : List B := match Nat.decLt j h with
  | isTrue _ => sh e F j
  | isFalse _ => []

theorem shc_flat (h : Nat) : ∀ J, J ≤ h → flat (shc e F h) J = flat (sh e F) J
  | 0, _ => rfl
  | J + 1, hJ => by
    have q : shc e F h J = sh e F J := by
      unfold shc
      cases Nat.decLt J h with
      | isTrue _ => rfl
      | isFalse n => exact absurd hJ n
    show shc e F h J ++ flat (shc e F h) J = sh e F J ++ flat (sh e F) J
    rw [q, shc_flat h J (Nat.le_of_succ_le hJ)]
end

/-! ## the masses -/

variable (O : ORing K)

/-- the numbers 2 sin((2π k + θ)/(4h)) of one direction: the rules which are used -/
structure Dir (h : Nat) (s : Nat → R) : Prop where
  rc : ∃ p, O.le p (tw K) ∧ ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k))
  sn : ∀ k, k < h + h → O.le K.zero (s k)
  se : s (h + h) = K.neg (s 0)
  sl : ∀ c, c + 1 = h → O.le (s 0) (s (h + c))
  top : O.le K.one (s h)

/-- the bound of the shell j + 1 -/
def lb (j : Nat) : R := K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1)))
/-- the square of 4h -/
def hh (h : Nat) : R := K.mul (cN K (h + h + (h + h))) (cN K (h + h + (h + h)))

theorem one_d (h1 : O.le K.zero K.one) (h : Nat) (s : Nat → R) (D : Dir K O h s) (j : Nat) (hj : j < h) (a : Nat) (ha : a ∈ en2 h (j + 1)) :
    O.le (lb K j) (K.mul (hh K h) (K.mul (s a) (s a))) := by
  obtain ⟨p, hp, hs⟩ := D.rc
  obtain ⟨i, hi⟩ := exi (j + 1) h hj
  have e : i + (j + 1) = h := (Nat.add_comm i (j + 1)).trans hi
  have M := TwMass.mass K O p s hs hp h D.sn D.se h1 D.top i j e (D.sl (i + j) e)
  cases mem_en2 h (j + 1) a ha with
  | inl x =>
    rw [x]
    exact M.1
  | inr x =>
    have y : sb (h + h) (j + 1) = h + i := by
      have z : h + h = h + i + (j + 1) := by
        rw [Nat.add_assoc, e]
      rw [z]
      exact sb_eq (h + i) (j + 1)
    rw [x, y]
    exact M.2

theorem pick (z n x y w : R) (n0 : O.le K.zero n) (x0 : O.le K.zero x) (y0 : O.le K.zero y) (w0 : O.le K.zero w)
    (c : O.le z (K.mul n x) ∨ O.le z (K.mul n y) ∨ O.le z (K.mul n w)) : O.le z (K.mul n (K.add x (K.add y w))) := by
  cases c with
  | inl l => exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ l) (O.mul_nonneg _ _ n0 (nn_add K O _ _ y0 w0))) (by lib_ring)
  | inr c =>
    cases c with
    | inl l => exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ l) (O.mul_nonneg _ _ n0 (nn_add K O _ _ x0 w0))) (by lib_ring)
    | inr l => exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ l) (O.mul_nonneg _ _ n0 (nn_add K O _ _ x0 y0))) (by lib_ring)

section
variable (A B C : Nat → R)

/-- the mass of a mode -/
def ms (a b c : Nat) : R := K.add (K.mul (A a) (A a)) (K.add (K.mul (B b) (B b)) (K.mul (C c) (C c)))

theorem ms_nn (a b c : Nat) : O.le K.zero (ms K A B C a b c) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))

/-- **the masses of a shell** -/
theorem low (h1 : O.le K.zero K.one) (h : Nat) (DA : Dir K O h A) (DB : Dir K O h B) (DC : Dir K O h C) (j : Nat) (hj : j < h) (m : R)
    (hm : m ∈ sh (en2 h) (ms K A B C) j) : BoxModes.Lg K O (h + h + (h + h)) j m := by
  have N := SU2CharExp.cN_nn K O h1 (h + h + (h + h))
  have n0 : O.le K.zero (hh K h) := O.mul_nonneg _ _ N N
  have sq := TwistGap.sq0 K O
  have P : ∀ a b c, (a ∈ en2 h (j + 1) ∨ b ∈ en2 h (j + 1) ∨ c ∈ en2 h (j + 1)) → BoxModes.Lg K O (h + h + (h + h)) j (ms K A B C a b c) := fun a b c e =>
    ⟨ms_nn K O A B C a b c, pick K O (lb K j) (hh K h) _ _ _ n0 (sq _) (sq _) (sq _) (by
      cases e with
      | inl e => exact Or.inl (one_d K O h1 h A DA j hj a e)
      | inr e =>
        cases e with
        | inl e => exact Or.inr (Or.inl (one_d K O h1 h B DB j hj b e))
        | inr e => exact Or.inr (Or.inr (one_d K O h1 h C DC j hj c e)))⟩
  have X := mem_tri (ms K A B C) (BoxModes.Lg K O (h + h + (h + h)) j) (en2 h (j + 1)) (up (en2 h) (j + 1)) (up (en2 h) (j + 1)) (fun a ha b _ c _ => P a b c (Or.inl ha))
  have Y := mem_tri (ms K A B C) (BoxModes.Lg K O (h + h + (h + h)) j) (up (en2 h) j) (en2 h (j + 1)) (up (en2 h) (j + 1)) (fun a _ b hb c _ => P a b c (Or.inr (Or.inl hb)))
  have Z := mem_tri (ms K A B C) (BoxModes.Lg K O (h + h + (h + h)) j) (up (en2 h) j) (up (en2 h) j) (en2 h (j + 1)) (fun a _ b _ c hc => P a b c (Or.inr (Or.inr hc)))
  exact Or.elim (TorusComb.mem_ap m _ _ hm) (X m) (fun x => Or.elim (TorusComb.mem_ap m _ _ x) (Y m) (Z m))

/-- **the determinants with and without a phase round the chain, with phases in the transverse directions** -/
theorem ratio (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (h T : Nat) (hT : h + h + (h + h) + (h + h + (h + h)) ≤ T)
    (DA : Dir K O h A) (DB : Dir K O h B) (DC : Dir K O h C) (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) :
    O.le (pr K (fun m => dt K m (T + T)) (flat (sh (en2 h) (ms K A B C)) h)) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh (en2 h) (ms K A B C)) h)) ∧
    O.le (K.mul (cN K 3) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh (en2 h) (ms K A B C)) h)))
      (K.mul (cN K 16) (pr K (fun m => dt K m (T + T)) (flat (sh (en2 h) (ms K A B C)) h))) := by
  have l : ∀ j, (shc (en2 h) (ms K A B C) h j).length ≤ 26 * ((j + 1) * (j + 1)) := fun j => by
    unfold shc
    cases Nat.decLt j h with
    | isTrue _ => exact len_sh (en2 h) (len_en2 h) (ms K A B C) j
    | isFalse _ => exact Nat.zero_le _
  have g : ∀ j m, m ∈ shc (en2 h) (ms K A B C) h j → BoxModes.Lg K O (h + h + (h + h)) j m := fun j m hm => by
    unfold shc at hm
    revert hm
    cases Nat.decLt j h with
    | isTrue hj => exact fun hm => low K O A B C h1 h DA DB DC j hj m hm
    | isFalse _ => exact fun hm => nomatch hm
  have b := TwMass.ratio_g K O h1 r hr r0 q hq q0 (h + h + (h + h)) T hT (shc (en2 h) (ms K A B C) h) l g h τ t0 t4
  rw [shc_flat (en2 h) (ms K A B C) h h (Nat.le_refl h)] at b
  exact b
end

end TwShell
#print axioms TwShell.sb_eq
#print axioms TwShell.len_en2
#print axioms TwShell.mem_en2
#print axioms TwShell.len_up
#print axioms TwShell.len_sh
#print axioms TwShell.cube_eq
#print axioms TwShell.shc_flat
#print axioms TwShell.one_d
#print axioms TwShell.pick
#print axioms TwShell.ms_nn
#print axioms TwShell.low
#print axioms TwShell.ratio
