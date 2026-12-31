/-
  ym/TwBox — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 10): the ratio of the determinants with and without
  a phase round a chain which is shorter than the other sides of the box.
  The three transverse directions have the side 2 ρ g and any phases in [0, π]; the chain has 2T sites with T ≥ 8 g.  The modes are those of
  ym/TwShell, the division into families is the one of ym/TwSplit.
    block    a product over n < ρ (J + 1) as the part below ρ and the parts ρ (j + 1) + s
    shells   the product over all shells of the box as a product over n < ρ (H + 1), H = ρ g
    ratio    **∏ dt ≤ ∏ (dt + τ) and 3^M ∏ (dt + τ) ≤ 16^M (1 + ρ²)^N ∏ dt over all modes other than (0,0,0), M = 4 ρ³, N = 26 ρ³**
  The constant depends on ρ only, not on g.  It grows like the exponential of ρ³.  The mode (0,0,0) is left out: its mass may be 0.
  Over every ordered commutative ring with the inverses of the numbers j + 1 and of 64.  Lean 4 core only, no axioms.
-/
import ym.TwSplit
import ym.TwShell

namespace TwBox

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN)
open TwGroup (pw pw_nn mul2)
open RingSwap (pn pn_cg pn_ad pn_mu pn_1)
open TwShell (sh shc en2 ms Dir)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem block (f : Nat → R) (ρ : Nat) : ∀ J, pn K f (ρ * (J + 1)) = K.mul (pn K f ρ) (pn K (fun s => pn K (fun j => f (ρ * (j + 1) + s)) J) ρ)
  | 0 => by
    show pn K f (ρ * 1) = K.mul (pn K f ρ) (pn K (fun _ => K.one) ρ)
    rw [pn_1, Nat.mul_one]
    lib_ring
  | J + 1 => by
    have e : ρ * (J + 1 + 1) = ρ * (J + 1) + ρ := rfl
    rw [e, pn_ad, block f ρ J]
    show _ = K.mul (pn K f ρ) (pn K (fun s => K.mul (pn K (fun j => f (ρ * (j + 1) + s)) J) (f (ρ * (J + 1) + s))) ρ)
    rw [pn_mu K (fun s => pn K (fun j => f (ρ * (j + 1) + s)) J) (fun s => f (ρ * (J + 1) + s)) ρ]
    lib_ring

theorem flat_pn (g : R → R) (f : Nat → List R) : ∀ J, pr K g (flat f J) = pn K (fun j => pr K g (f j)) J
  | 0 => rfl
  | J + 1 => by
    show pr K g (f J ++ flat f J) = K.mul (pn K (fun j => pr K g (f j)) J) (pr K g (f J))
    rw [pr_app, flat_pn g f J]
    lib_ring

section
variable (A B C : Nat → R) (H : Nat)

/-- the modes of the shell n, nothing for n = 0 and n > H -/
def GG : Nat → List R
  | 0 => []
  | j + 1 => shc (en2 H) (ms K A B C) H j

theorem GG_far (i : Nat) : GG K A B C H (H + 1 + i) = [] := by
  have e : H + 1 + i = H + i + 1 := by lib_nat
  rw [e]
  show shc (en2 H) (ms K A B C) H (H + i) = []
  unfold shc
  cases Nat.decLt (H + i) H with
  | isTrue h => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right H i) h) (Nat.lt_irrefl H)
  | isFalse _ => rfl

theorem GG_len : ∀ n, (GG K A B C H n).length ≤ 26 * (n * n)
  | 0 => Nat.zero_le _
  | j + 1 => by
    show (shc (en2 H) (ms K A B C) H j).length ≤ _
    unfold shc
    cases Nat.decLt j H with
    | isTrue _ => exact TwShell.len_sh (en2 H) (TwShell.len_en2 H) (ms K A B C) j
    | isFalse _ => exact Nat.zero_le _

theorem GG_low (h1 : O.le K.zero K.one) (DA : Dir K O H A) (DB : Dir K O H B) (DC : Dir K O H C) : ∀ n m, m ∈ GG K A B C H n →
    O.le K.zero m ∧ O.le (K.mul (fo K) (K.mul (cN K n) (cN K n))) (K.mul (K.mul (cN K (H + H + (H + H))) (cN K (H + H + (H + H)))) m)
  | 0, _, hm => nomatch hm
  | j + 1, m, hm => by
    have hm' : m ∈ shc (en2 H) (ms K A B C) H j := hm
    unfold shc at hm'
    revert hm'
    cases Nat.decLt j H with
    | isTrue hj => exact fun hm => TwShell.low K O A B C h1 H DA DB DC j hj m hm
    | isFalse _ => exact fun hm => nomatch hm

theorem tail_1 (f : Nat → R) (n : Nat) (h : ∀ i, f (n + i) = K.one) : ∀ i, pn K f (n + i) = pn K f n
  | 0 => rfl
  | i + 1 => by
    show K.mul (pn K f (n + i)) (f (n + i)) = pn K f n
    rw [tail_1 f n h i, h i]
    lib_ring

/-- **all shells of the box** -/
theorem shells (g : R → R) (p : Nat) : pr K g (flat (sh (en2 H) (ms K A B C)) H) = pn K (fun n => pr K g (GG K A B C H n)) ((p + 1) * (H + 1)) := by
  have e : (p + 1) * (H + 1) = H + 1 + p * (H + 1) := by lib_nat
  rw [e, tail_1 K _ (H + 1) (fun i => by rw [GG_far K A B C H i]; rfl) (p * (H + 1)), TwSplit.pn_hd, ← TwShell.shc_flat (en2 H) (ms K A B C) H H (Nat.le_refl H), flat_pn]
  exact (K.one_mul _).symm

/-- the modes of the shells below n -/
def lw (G : Nat → List R) : Nat → List R
  | 0 => []
  | n + 1 => G n ++ lw G n

theorem lw_pn (g : R → R) (G : Nat → List R) : ∀ n, pr K g (lw G n) = pn K (fun n => pr K g (G n)) n
  | 0 => rfl
  | n + 1 => by
    show pr K g (G n ++ lw G n) = K.mul (pn K (fun n => pr K g (G n)) n) (pr K g (G n))
    rw [pr_app, lw_pn g G n]
    lib_ring

theorem lw_mem (G : Nat → List R) (P : R → Prop) (h : ∀ n m, m ∈ G n → P m) : ∀ n m, m ∈ lw G n → P m
  | 0, _, hm => nomatch hm
  | n + 1, m, hm => Or.elim (TorusComb.mem_ap m _ _ hm) (h n m) (lw_mem G P h n m)

theorem lw_len (G : Nat → List R) (h : ∀ n, (G n).length ≤ 26 * (n * n)) (ρ : Nat) : ∀ n, n ≤ ρ → (lw G n).length ≤ n * (26 * (ρ * ρ))
  | 0, _ => Nat.zero_le _
  | n + 1, hn => by
    show (G n ++ lw G n).length ≤ _
    have l := Nat.le_of_succ_le hn
    rw [BoxModes.ln]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (h n) (Nat.mul_le_mul_left 26 (Nat.mul_le_mul l l))) (lw_len G h ρ n l)) (Nat.le_of_eq (by lib_nat))
end

/-- a power of a number ≥ 1 grows -/
theorem pw_mo (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.one a) (n : Nat) : ∀ i, O.le (pw K a n) (pw K a (n + i))
  | 0 => O.le_refl _
  | i + 1 => by
    have p := pw_nn K O h1 a (O.le_trans _ _ _ h1 ha) (n + i)
    refine O.le_trans _ _ _ (pw_mo h1 a ha n i) (of_cert K O _ _ _ (O.mul_nonneg _ _ p (to_sub K O _ _ ha)) ?_)
    show K.add (K.mul (pw K a (n + i)) a) (K.neg (pw K a (n + i))) = _
    lib_ring

theorem mul_r (a b d : R) (h : O.le a b) (d0 : O.le K.zero d) : O.le (K.mul a d) (K.mul b d) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) d0) (by lib_ring)

theorem one_ad (c : R) (h : O.le K.zero c) : O.le K.one (K.add K.one c) := of_cert K O _ _ _ h (by lib_ring)

theorem al5 (a b c d e s t : R) : K.add (K.mul (K.mul b c) (K.mul e t)) (K.neg (K.mul a (K.mul d s))) =
    K.add (K.mul (K.mul c e) (K.mul b t)) (K.neg (K.mul d (K.mul a s))) := by lib_ring

/-- **the determinants with and without a phase round a short chain** -/
theorem ratio (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (p g T : Nat) (hT : 4 * g + 4 * g ≤ T)
    (A B C : Nat → R) (DA : Dir K O ((p + 1) * g) A) (DB : Dir K O ((p + 1) * g) B) (DC : Dir K O ((p + 1) * g) C)
    (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) :
    O.le (pr K (fun m => dt K m (T + T)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g)))
      (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g))) ∧
    O.le (K.mul (pw K (cN K 3) ((p + 1) * (4 * ((p + 1) * (p + 1))))) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g))))
      (K.mul (K.mul (pw K (cN K 16) ((p + 1) * (4 * ((p + 1) * (p + 1))))) (pw K (K.add K.one (K.mul (cN K (p + 1)) (cN K (p + 1)))) ((p + 1) * (26 * ((p + 1) * (p + 1))))))
        (pr K (fun m => dt K m (T + T)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g)))) := by
  have eH : (p + 1) * g + (p + 1) * g + ((p + 1) * g + (p + 1) * g) = (p + 1) * (4 * g) := by lib_nat
  have Gl := GG_len K A B C ((p + 1) * g)
  have Gm := GG_low K O A B C ((p + 1) * g) h1 DA DB DC
  rw [eH] at Gm
  rw [shells K A B C ((p + 1) * g) _ p, shells K A B C ((p + 1) * g) _ p, block, block]
  obtain ⟨x0, x1, x2⟩ := TwSplit.groups K O T τ (4 * g) (p + 1) (GG K A B C ((p + 1) * g)) Gl Gm h1 r hr r0 q hq q0 hT t0 t4 (Nat.succ_pos p) ((p + 1) * g)
  have ρ0 := SU2CharExp.cN_nn K O h1 (p + 1)
  have c0 := O.mul_nonneg _ _ ρ0 ρ0
  have lo : ∀ n m, m ∈ GG K A B C ((p + 1) * g) n → O.le K.zero (dt K m (T + T)) ∧ O.le (fo K) (K.mul (K.mul (cN K (p + 1)) (cN K (p + 1))) (dt K m (T + T))) := fun n m hm => by
    cases n with
    | zero => exact nomatch hm
    | succ n =>
      obtain ⟨a, b⟩ := TwSplit.low_c K O T (4 * g) (p + 1) (GG K A B C ((p + 1) * g)) Gm h1 hT (n + 1) (Nat.succ_pos n) m hm
      exact ⟨dt_nn K O h1 m a (T + T), b⟩
  have ml := lw_mem (GG K A B C ((p + 1) * g)) _ lo (p + 1)
  obtain ⟨y0, y1, y2⟩ := TwGroup.few K O h1 (fun m => dt K m (T + T)) τ _ c0 t0 t4 (lw (GG K A B C ((p + 1) * g)) (p + 1)) ml
  have y3 := TwistDet.pr_le K O h1 (fun m => dt K m (T + T)) (fun m => K.add (dt K m (T + T)) (τ m)) (lw (GG K A B C ((p + 1) * g)) (p + 1)) (fun m hm =>
    ⟨(ml m hm).1, of_cert K O _ _ _ (t0 m) (by
      generalize dt K m (T + T) = x
      generalize τ m = y
      lib_ring)⟩)
  obtain ⟨i, hi⟩ := BoxModes.exi _ _ (lw_len (GG K A B C ((p + 1) * g)) Gl (p + 1) (p + 1) (Nat.le_refl _))
  have w := pw_mo K O h1 (K.add K.one (K.mul (cN K (p + 1)) (cN K (p + 1)))) (one_ad K O _ c0) (lw (GG K A B C ((p + 1) * g)) (p + 1)).length i
  rw [hi] at w
  have y4 := O.le_trans _ _ _ y2 (mul_r K O _ _ _ w y0)
  rw [lw_pn] at y0 y1 y3 y4
  rw [lw_pn] at y3 y4
  have p3 := pw_nn K O h1 (cN K 3) (SU2CharExp.cN_nn K O h1 3) ((p + 1) * (4 * ((p + 1) * (p + 1))))
  refine ⟨mul2 K O _ _ _ _ y0 x0 y3 x1, ?_⟩
  have m := mul2 K O _ _ _ _ y1 (O.mul_nonneg _ _ p3 (O.le_trans _ _ _ x0 x1)) y4 x2
  exact of_cert K O _ _ _ (to_sub K O _ _ m) (al5 K _ _ _ _ _ _ _)

end TwBox
#print axioms TwBox.block
#print axioms TwBox.flat_pn
#print axioms TwBox.GG_far
#print axioms TwBox.GG_len
#print axioms TwBox.GG_low
#print axioms TwBox.tail_1
#print axioms TwBox.shells
#print axioms TwBox.lw_pn
#print axioms TwBox.lw_mem
#print axioms TwBox.lw_len
#print axioms TwBox.pw_mo
#print axioms TwBox.ratio
#print axioms TwBox.mul_r
#print axioms TwBox.one_ad
#print axioms TwBox.al5
