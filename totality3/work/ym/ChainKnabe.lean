/-
  ym/ChainKnabe — T45 / T45C, step CL3 (UV4): ym/KnabeGap.knabe is not vacuous.  For a chain of n sites covered by the
  n + L blocks B = 0, …, n + L − 1, block B containing the sites i with i ≤ B ≤ i + L (blocks of L + 1 sites, cut at the ends):
    cnt_self   every site lies in exactly L + 1 blocks
    cnt_gap    sites i and i + d (1 ≤ d ≤ L) lie together in exactly L + 1 − d blocks, and in none when d > L
    chain_gap  hence, if every block has <H_B²> ≥ ε <H_B> and <P_i v, P_j v> ≥ 0 for sites at distance ≥ 2 (commuting
               projections), then ε (L+1) <H> ≤ L <H²> + <H>: a block gap above 1/(L+1) gives a gap in every length n
  Counts are sums of ones in an arbitrary commutative ring with an order.  Lean 4 core only, no axioms.
-/
import ym.KnabeGap
import ym.L1Full
import ym.TripleA

namespace ChainKnabe

open YMChain QBinom UVRec KnabeGap

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ltb : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltb a b

theorem ltb_t : ∀ a b, a < b → ltb a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => ltb_t a b (Nat.lt_of_succ_lt_succ h)

theorem ltb_f : ∀ a b, b ≤ a → ltb a b = false
  | a, 0, _ => by cases a <;> rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ltb_f a b (Nat.le_of_succ_le_succ h)

/-- the number n as a sum of ones -/
def nn (K : DetChain.CRing R) (n : Nat) : R := sumN K (fun _ => K.one) n

/-- indicator of a ≤ B < b -/
def iv (K : DetChain.CRing R) (a b B : Nat) : R := cond (ltb B a) K.zero (cond (ltb B b) K.one K.zero)

theorem iv_lo (a b B : Nat) (h : B < a) : iv K a b B = K.zero := by unfold iv; rw [ltb_t B a h]; rfl
theorem iv_in (a b B : Nat) (h1 : a ≤ B) (h2 : B < b) : iv K a b B = K.one := by
  unfold iv; rw [ltb_f B a h1, ltb_t B b h2]; rfl
theorem iv_hi (a b B : Nat) (h1 : a ≤ B) (h2 : b ≤ B) : iv K a b B = K.zero := by
  unfold iv; rw [ltb_f B a h1, ltb_f B b h2]; rfl

/-- **counting an interval**: Σ_{B < a + c + d} [a ≤ B < a + c] = c -/
theorem count (a c d : Nat) : sumN K (iv K a (a + c)) (a + c + d) = nn K c := by
  rw [TripleA.sumN_split K (iv K a (a + c)) (a + c) d, TripleA.sumN_split K (iv K a (a + c)) a c]
  have z1 : sumN K (iv K a (a + c)) a = K.zero :=
    (SecondRing.sumN_ext_lt K _ _ a (fun B hB => iv_lo K a (a + c) B hB)).trans (sum_zero K a)
  have o1 : sumN K (fun k => iv K a (a + c) (a + k)) c = nn K c :=
    SecondRing.sumN_ext_lt K _ _ c (fun k hk => iv_in K a (a + c) (a + k) (Nat.le_add_right _ _) (Nat.add_lt_add_left hk a))
  have z2 : sumN K (fun k => iv K a (a + c) (a + c + k)) d = K.zero :=
    (sumN_ext K _ _ (fun k => iv_hi K a (a + c) (a + c + k) (Nat.le_trans (Nat.le_add_right a c) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)) d).trans (sum_zero K d)
  rw [z1, o1, z2]
  lib_ring

/-- block B contains site i iff i ≤ B ≤ i + L -/
def w (K : DetChain.CRing R) (L : Nat) (B i : Nat) : R := iv K i (i + (L + 1)) B

theorem iv_mul (a b c B : Nat) (hab : a ≤ b) :
    K.mul (iv K a c B) (iv K b c B) = iv K b c B := by
  cases Nat.lt_or_ge B b with
  | inl h => rw [iv_lo K b c B h]; lib_ring
  | inr h =>
    cases Nat.lt_or_ge B c with
    | inl h2 => rw [iv_in K a c B (Nat.le_trans hab h) h2, iv_in K b c B h h2]; lib_ring
    | inr h2 => rw [iv_hi K b c B h h2]; lib_ring

/-- the product of the indicators of sites i and i + d (d ≤ L + 1) is the indicator of [i + d, i + L + 1) -/
theorem w_pair (L i d B : Nat) (hd : d ≤ L + 1) :
    K.mul (w K L B i) (w K L B (i + d)) = iv K (i + d) (i + (L + 1)) B := by
  unfold w
  cases Nat.lt_or_ge B (i + (L + 1)) with
  | inl h =>
    have e : iv K (i + d) (i + d + (L + 1)) B = iv K (i + d) (i + (L + 1)) B := by
      cases Nat.lt_or_ge B (i + d) with
      | inl h1 => rw [iv_lo K _ _ B h1, iv_lo K _ _ B h1]
      | inr h1 => rw [iv_in K _ _ B h1 (Nat.lt_of_lt_of_le h (by rw [show i + d + (L + 1) = i + (L + 1) + d by lib_nat]; exact Nat.le_add_right _ _)), iv_in K _ _ B h1 h]
    rw [e]
    exact iv_mul K i (i + d) (i + (L + 1)) B (Nat.le_add_right _ _)
  | inr h =>
    rw [iv_hi K i (i + (L + 1)) B (Nat.le_trans (Nat.le_add_right _ _) h) h,
      iv_hi K (i + d) (i + (L + 1)) B (Nat.le_trans (Nat.add_le_add_left hd i) h) h]
    lib_ring

theorem cnt_split (L i d c n : Nat) (hc : d + c = L + 1) (hn : i + d < n) :
    cnt K (w K L) (n + L) i (i + d) = nn K c := by
  have hd : d ≤ L + 1 := by rw [← hc]; exact Nat.le_add_right _ _
  obtain ⟨e, he⟩ := L1Zero.ex_add (i + d + 1) n hn
  unfold cnt
  rw [sumN_ext K _ _ (fun B => w_pair K L i d B hd) (n + L)]
  have e1 : i + (L + 1) = i + d + c := by rw [← hc]; lib_nat
  have t : i + d + 1 + e + (L + 1) = i + d + c + (d + e) + 1 := by rw [← hc]; lib_nat
  have e2 : n + L = i + d + c + (d + e) := by
    rw [he]
    have t2 : i + d + 1 + e + L + 1 = i + d + c + (d + e) + 1 := by rw [← t]; lib_nat
    exact Nat.succ.inj t2
  rw [e1, e2]
  exact count K (i + d) c (d + e)

/-- sites farther apart than the block length share no block -/
theorem cnt_far (L i d n : Nat) (hd : L + 1 ≤ d) : cnt K (w K L) n i (i + d) = K.zero := by
  unfold cnt
  refine (sumN_ext K _ _ (fun B => ?_) n).trans (sum_zero K n)
  unfold w
  cases Nat.lt_or_ge B (i + (L + 1)) with
  | inl h => rw [iv_lo K (i + d) _ B (Nat.lt_of_lt_of_le h (Nat.add_le_add_left hd i))]; lib_ring
  | inr h => rw [iv_hi K i _ B (Nat.le_trans (Nat.le_add_right _ _) h) h]; lib_ring

theorem cnt_symm (L n i j : Nat) : cnt K (w K L) n i j = cnt K (w K L) n j i :=
  sumN_ext K _ _ (fun B => K.mul_comm _ _) n

theorem nn_nn (h1 : O.le K.zero K.one) : ∀ c, O.le K.zero (nn K c)
  | 0 => O.le_refl _
  | c + 1 => nn_add K O _ _ (nn_nn h1 c) h1

theorem nn_mono (h1 : O.le K.zero K.one) (c e : Nat) : O.le (nn K c) (nn K (c + e)) := by
  unfold nn
  rw [TripleA.sumN_split K (fun _ => K.one) c e]
  exact of_cert K O _ _ _ (nn_nn K O h1 e) (by unfold nn; lib_ring)

theorem lt_ne : ∀ a b : Nat, a ≤ b → a ≠ b → a < b
  | 0, 0, _, h => absurd rfl h
  | 0, _ + 1, _, _ => Nat.zero_lt_succ _
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h, n => Nat.succ_lt_succ (lt_ne a b (Nat.le_of_succ_le_succ h) (fun e => n (congrArg Nat.succ e)))

theorem antisymm' : ∀ a b : Nat, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h, g => congrArg Nat.succ (antisymm' a b (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g))

theorem lt_or_gt' (i j : Nat) (h : i ≠ j) : i < j ∨ j < i := by
  cases Nat.lt_or_ge i j with
  | inl l => exact Or.inl l
  | inr g => exact Or.inr (lt_ne j i g (fun e => h e.symm))

/-- the pair counts of the chain in the form required by ym/KnabeGap.knabe -/
theorem pair_ok (h1 : O.le K.zero K.one) (L n : Nat) (g : Nat → Nat → R)
    (hcomm : ∀ i j, i + 2 ≤ j → j < n → O.le K.zero (g i j) ∧ O.le K.zero (g j i)) (i j : Nat) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : cnt K (w K L) (n + L) i j = nn K L ∨ (O.le (cnt K (w K L) (n + L) i j) (nn K L) ∧ O.le K.zero (g i j)) := by
  have one_side : ∀ a b, a < b → b < n → (b = a + 1 → cnt K (w K L) (n + L) a b = nn K L) ∧
      (a + 2 ≤ b → O.le (cnt K (w K L) (n + L) a b) (nn K L)) := by
    intro a b hab hb
    obtain ⟨d, hd⟩ := L1Zero.ex_add a b (Nat.le_of_lt hab)
    rw [hd] at hb ⊢
    refine ⟨fun e => ?_, fun h2 => ?_⟩
    · have d1 : d = 1 := L1Full.cancel_add a d 1 e
      rw [d1] at hb ⊢
      exact cnt_split K L a 1 L n (Nat.add_comm 1 L) hb
    · have d2 : 2 ≤ d := L1Full.cancel_le a 2 d h2
      cases Nat.lt_or_ge d (L + 1) with
      | inl hl =>
        obtain ⟨c, hc⟩ := L1Zero.ex_add d (L + 1) (Nat.le_of_lt hl)
        rw [cnt_split K L a d c n hc.symm hb]
        obtain ⟨u, hu⟩ := L1Zero.ex_add 2 d d2
        have hL : L = c + (u + 1) := by
          have t : L + 1 = c + (u + 1) + 1 := by rw [hc, hu]; lib_nat
          exact Nat.succ.inj t
        rw [hL]
        exact nn_mono K O h1 c (u + 1)
      | inr hg => rw [cnt_far K L a d (n + L) hg]; exact nn_nn K O h1 L
  cases lt_or_gt' i j hij with
  | inl h =>
    cases Nat.lt_or_ge (i + 1) j with
    | inr h2 => exact Or.inl ((one_side i j h hj).1 (antisymm' _ _ h2 h))
    | inl h2 => exact Or.inr ⟨(one_side i j h hj).2 h2, (hcomm i j h2 hj).1⟩
  | inr h =>
    rw [cnt_symm K L (n + L) i j]
    cases Nat.lt_or_ge (j + 1) i with
    | inr h2 => exact Or.inl ((one_side j i h hi).1 (antisymm' _ _ h2 h))
    | inl h2 => exact Or.inr ⟨(one_side j i h hi).2 h2, (hcomm j i h2 hi).2⟩

/-- **the chain instance**: a gap above 1/(L+1) in every block of L + 1 sites gives a gap in every length n -/
theorem chain_gap (h1 : O.le K.zero K.one) (L n : Nat) (p : Nat → R) (g : Nat → Nat → R) (ε : R)
    (hloc : ∀ B, B < n + L → O.le (K.mul ε (sumN K (fun i => K.mul (w K L B i) (p i)) n))
      (sumN K (fun i => sumN K (fun j => K.mul (K.mul (w K L B i) (w K L B j)) (g i j)) n) n))
    (hg : ∀ i, i < n → g i i = p i)
    (hcomm : ∀ i j, i + 2 ≤ j → j < n → O.le K.zero (g i j) ∧ O.le K.zero (g j i)) :
    O.le (K.mul (K.mul ε (nn K (L + 1))) (sumN K p n))
      (K.add (K.mul (nn K L) (sumN K (fun i => sumN K (fun j => g i j) n) n)) (sumN K p n)) := by
  have hw : ∀ i, i < n → sumN K (fun B => w K L B i) (n + L) = nn K (L + 1) := fun i hi => by
    obtain ⟨e, he⟩ := L1Zero.ex_add (i + 1) n hi
    have e2 : n + L = i + (L + 1) + e := by rw [he]; lib_nat
    show sumN K (iv K i (i + (L + 1))) (n + L) = _
    rw [e2]
    exact count K i (L + 1) e
  have hd : ∀ i, i < n → cnt K (w K L) (n + L) i i = nn K (L + 1) := fun i hi =>
    cnt_split K L i 0 (L + 1) n (Nat.zero_add _) hi
  have k := knabe K O h1 (w K L) g p (n + L) n ε (nn K (L + 1)) (nn K L) hloc hw hd hg
    (fun i j hi hj hij => pair_ok K O h1 L n g hcomm i j hi hj hij)
  have e : K.add (nn K (L + 1)) (K.neg (nn K L)) = K.one := by
    show K.add (K.add (nn K L) K.one) (K.neg (nn K L)) = K.one
    lib_ring
  rw [e, K.one_mul] at k
  exact k

end ChainKnabe

#print axioms ChainKnabe.count
#print axioms ChainKnabe.w_pair
#print axioms ChainKnabe.cnt_split
#print axioms ChainKnabe.cnt_far
#print axioms ChainKnabe.pair_ok
#print axioms ChainKnabe.chain_gap
