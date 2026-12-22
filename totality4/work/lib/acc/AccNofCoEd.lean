/-
  lib/acc/AccNofCoEd.lean — T46 shared library, P vs NP cell 5' (round 30b of work/PNP_MAG.md): element distinctness is
  easy for number-on-forehead protocols. With at least three players, whatever player holds each block on the forehead,
  every pair of blocks is seen in full by some player holding neither; each player broadcasts one bit ("I see an equal
  pair"), and the OR of the k bits is co-ED. So the route nof_fanin_lb (AccNofFanin) can never give lower bounds for
  ED / co-ED (wall W6, exact form in round 30a).
    anyB, anyP     bounded Boolean search over indices / index pairs i < j < n
    bitP           the bit of player p: an equal pair among blocks not on p's forehead
    bit_view       bitP p does not depend on the blocks on p's forehead
    nof_coed       for k ≥ 3 players: OR over p < k of bitP p = co-ED
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccNofCoEd

def anyB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => anyB n f || f n

def anyP (n : Nat) (P : Nat → Nat → Bool) : Bool := anyB n (fun j => anyB j (fun i => P i j))

theorem anyB_mono (f g : Nat → Bool) (h : ∀ i, f i = true → g i = true) : ∀ n, anyB n f = true → anyB n g = true
  | 0, e => e
  | n + 1, e => by
    show (anyB n g || g n) = true
    have e' : (anyB n f || f n) = true := e
    cases hf : anyB n f with
    | true => rw [anyB_mono f g h n hf]; rfl
    | false =>
      rw [hf] at e'
      have : f n = true := e'
      rw [h n this]; cases anyB n g <;> rfl

theorem anyB_intro (f : Nat → Bool) (i : Nat) (hi : f i = true) : ∀ n, i < n → anyB n f = true
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show (anyB n f || f n) = true
    match Nat.lt_or_ge i n with
    | .inl hl => rw [anyB_intro f i hi n hl]; rfl
    | .inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have hn : f n = true := e ▸ hi
      rw [hn]; cases anyB n f <;> rfl

theorem anyB_elim (f : Nat → Bool) : ∀ n, anyB n f = true → ∃ i, i < n ∧ f i = true
  | 0, e => Bool.noConfusion e
  | n + 1, e => by
    have e' : (anyB n f || f n) = true := e
    cases hf : anyB n f with
    | true => match anyB_elim f n hf with
      | ⟨i, hi, h⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    | false =>
      rw [hf] at e'
      exact ⟨n, Nat.lt_succ_self n, e'⟩

theorem anyB_congr (f g : Nat → Bool) (h : ∀ i, f i = g i) : ∀ n, anyB n f = anyB n g
  | 0 => rfl
  | n + 1 => by show (anyB n f || f n) = (anyB n g || g n); rw [anyB_congr f g h n, h n]

theorem anyP_mono (P Q : Nat → Nat → Bool) (h : ∀ i j, P i j = true → Q i j = true) (n : Nat) :
    anyP n P = true → anyP n Q = true :=
  anyB_mono _ _ (fun j => anyB_mono _ _ (fun i => h i j) j) n

theorem anyP_intro (P : Nat → Nat → Bool) (i j n : Nat) (hij : i < j) (hj : j < n) (h : P i j = true) : anyP n P = true :=
  anyB_intro _ j (anyB_intro _ i h j hij) n hj

theorem anyP_elim (P : Nat → Nat → Bool) (n : Nat) (e : anyP n P = true) : ∃ i j, i < j ∧ j < n ∧ P i j = true :=
  match anyB_elim _ n e with
  | ⟨j, hj, h⟩ => match anyB_elim _ j h with
    | ⟨i, hi, h'⟩ => ⟨i, j, hi, hj, h'⟩

theorem anyP_congr (P Q : Nat → Nat → Bool) (h : ∀ i j, P i j = Q i j) (n : Nat) : anyP n P = anyP n Q :=
  anyB_congr _ _ (fun j => anyB_congr _ _ (fun i => h i j) j) n

theorem and3_r : ∀ a b c : Bool, (a && b && c) = true → c = true
  | true, true, true, _ => rfl
  | false, _, _, e => Bool.noConfusion e
  | true, false, _, e => Bool.noConfusion e
  | true, true, false, e => Bool.noConfusion e

/-- co-ED on blocks 0..n-1 with values x i: some two blocks are equal. -/
def coED (n : Nat) (x : Nat → Nat) : Bool := anyP n (fun i j => x i == x j)

/-- the bit broadcast by player p (col i = the player holding block i on the forehead). -/
def bitP (n : Nat) (col x : Nat → Nat) (p : Nat) : Bool :=
  anyP n (fun i j => (!(col i == p)) && (!(col j == p)) && (x i == x j))

/-- **Player p's bit does not depend on the blocks on p's forehead.** -/
theorem bit_view (n : Nat) (col x y : Nat → Nat) (p : Nat) (h : ∀ i, (col i == p) = false → x i = y i) :
    bitP n col x p = bitP n col y p :=
  anyP_congr _ _ (fun i j => by
    cases hi : (col i == p) with
    | true => rfl
    | false =>
      cases hj : (col j == p) with
      | true => show ((!false) && (!true) && _) = ((!false) && (!true) && _); rfl
      | false => show ((!false) && (!false) && (x i == x j)) = ((!false) && (!false) && (y i == y j)); rw [h i hi, h j hj]) n

theorem pick3 (a b : Nat) : ∃ p, p < 3 ∧ (a == p) = false ∧ (b == p) = false := by
  cases h0a : (a == 0) with
  | false => cases h0b : (b == 0) with
    | false => exact ⟨0, by decide, h0a, h0b⟩
    | true =>
      cases h1a : (a == 1) with
      | false => exact ⟨1, by decide, h1a, by rw [Nat.eq_of_beq_eq_true h0b]; decide⟩
      | true => exact ⟨2, by decide, by rw [Nat.eq_of_beq_eq_true h1a]; decide, by rw [Nat.eq_of_beq_eq_true h0b]; decide⟩
  | true =>
    cases h1b : (b == 1) with
    | false => exact ⟨1, by decide, by rw [Nat.eq_of_beq_eq_true h0a]; decide, h1b⟩
    | true => exact ⟨2, by decide, by rw [Nat.eq_of_beq_eq_true h0a]; decide, by rw [Nat.eq_of_beq_eq_true h1b]; decide⟩

/-- **The k-bit simultaneous NOF protocol for co-ED (k ≥ 3).** -/
theorem nof_coed (n k : Nat) (hk : 3 ≤ k) (col x : Nat → Nat) :
    anyB k (fun p => bitP n col x p) = coED n x := by
  cases hc : coED n x with
  | true =>
    match anyP_elim _ n hc with
    | ⟨i, j, hij, hj, h⟩ => match pick3 (col i) (col j) with
      | ⟨p, hp, hpi, hpj⟩ =>
        exact anyB_intro _ p (anyP_intro _ i j n hij hj (by rw [hpi, hpj]; exact h)) k (Nat.lt_of_lt_of_le hp hk)
  | false =>
    cases hb : anyB k (fun p => bitP n col x p) with
    | false => rfl
    | true =>
      match anyB_elim _ k hb with
      | ⟨p, _, h⟩ =>
        have := anyP_mono _ (fun i j => x i == x j) (fun i j e => and3_r _ _ _ e) n h
        have hc' : anyP n (fun i j => x i == x j) = false := hc
        rw [hc'] at this; exact Bool.noConfusion this

end LibAccNofCoEd

#print axioms LibAccNofCoEd.anyB_mono
#print axioms LibAccNofCoEd.anyB_intro
#print axioms LibAccNofCoEd.anyB_elim
#print axioms LibAccNofCoEd.anyB_congr
#print axioms LibAccNofCoEd.anyP_mono
#print axioms LibAccNofCoEd.anyP_intro
#print axioms LibAccNofCoEd.anyP_elim
#print axioms LibAccNofCoEd.anyP_congr
#print axioms LibAccNofCoEd.and3_r
#print axioms LibAccNofCoEd.bit_view
#print axioms LibAccNofCoEd.pick3
#print axioms LibAccNofCoEd.nof_coed
