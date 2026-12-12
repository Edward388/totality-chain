/-
  lang/RootAll — T49, cycle 827 (general ℓ, step 2): **every n-th root of unity is a power of one of exact order n**,
  in any commutative ring without zero divisors (Quint1.five_cases is the case n = 5):
    Zl, len_Zl, ev_Zl, ev_xn   the coefficient list of xⁿ − 1 (leading first) and its value
    pows, mem_pows             [w^(k−1), …, w¹, w⁰] and membership
    lt_split                   j < k ⇒ k = j + (d + 1) for some d (structural, on Nat.le)
    dist_pows                  exact order n ⇒ the powers w⁰, …, w^(n−1) are distinct
    pw_one, pw_comm            1ʲ = 1, (wʲ)ⁿ = (wⁿ)ʲ
    all_roots                  wⁿ = 1 of exact order n, tⁿ = 1 ⇒ t is not different from every wʲ (j < n)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RootSum
import lang.RootBound
import lib.RingTac

namespace RootAll

open Frobenius RootBound

variable {R : Type} (K : DetChain.CRing R)

/-- coefficients of x^(m+1) − 1 after the leading one: m zeros and −1. -/
def Zl : Nat → List R
  | 0 => [K.neg K.one]
  | m + 1 => K.zero :: Zl m

theorem len_Zl : ∀ m : Nat, (Zl K m).length = m + 1
  | 0 => rfl
  | m + 1 => by
    show (Zl K m).length + 1 = m + 1 + 1
    rw [len_Zl m]

theorem ev_Zl (x : R) : ∀ m : Nat, evH K x (Zl K m) = K.neg K.one
  | 0 => by
    show K.add (K.mul (K.neg K.one) K.one) K.zero = K.neg K.one
    lib_ring
  | m + 1 => by
    show K.add (K.mul K.zero (pw K x (Zl K m).length)) (evH K x (Zl K m)) = K.neg K.one
    rw [ev_Zl x m]; lib_ring

theorem ev_xn (x : R) (m : Nat) : evH K x (K.one :: Zl K m) = K.add (pw K x (m + 1)) (K.neg K.one) := by
  show K.add (K.mul K.one (pw K x (Zl K m).length)) (evH K x (Zl K m)) = K.add (pw K x (m + 1)) (K.neg K.one)
  rw [len_Zl K m, ev_Zl K x m]; lib_ring

/-- [w^(k−1), …, w⁰]. -/
def pows (w : R) : Nat → List R
  | 0 => []
  | k + 1 => pw K w k :: pows w k

theorem len_pows (w : R) : ∀ k : Nat, (pows K w k).length = k
  | 0 => rfl
  | k + 1 => by
    show (pows K w k).length + 1 = k + 1
    rw [len_pows w k]

theorem mem_pows (w s : R) : ∀ k : Nat, YMChain.memL s (pows K w k) → ∃ j, j < k ∧ s = pw K w j
  | 0, h => nomatch h
  | k + 1, h => by
    cases h with
    | inl e => exact ⟨k, Nat.lt_succ_self k, e⟩
    | inr h' =>
      obtain ⟨j, hj, e⟩ := mem_pows w s k h'
      exact ⟨j, Nat.lt_succ_of_lt hj, e⟩

/-- j < k gives k = j + (d + 1), by recursion on the proof of j + 1 ≤ k. -/
theorem lt_split (j : Nat) : ∀ k : Nat, Nat.le (j + 1) k → ∃ d, k = j + (d + 1)
  | _, Nat.le.refl => ⟨0, rfl⟩
  | _, Nat.le.step h => by
    obtain ⟨d, e⟩ := lt_split j _ h
    exact ⟨d + 1, by rw [e]; rfl⟩

theorem dist_pows (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (w : R) (hw : w ≠ K.zero) (n : Nat)
    (hord : ∀ d, d + 1 < n → pw K w (d + 1) ≠ K.one) : ∀ k : Nat, k ≤ n → Dist (pows K w k)
  | 0, _ => trivial
  | k + 1, hk => by
    refine ⟨fun s hs => ?_, dist_pows hK h10 w hw n hord k (Nat.le_of_succ_le hk)⟩
    obtain ⟨j, hj, e⟩ := mem_pows K w s k hs
    obtain ⟨d, ek⟩ := lt_split j k hj
    have hd : d + 1 < n := Nat.lt_of_le_of_lt (by rw [ek]; exact Nat.le_add_left (d + 1) j) hk
    rw [e, ek]
    exact RootSum.pow_ne K hK w hw h10 j d (hord d hd)

theorem pw_one : ∀ j : Nat, pw K K.one j = K.one
  | 0 => rfl
  | j + 1 => by
    show K.mul (pw K K.one j) K.one = K.one
    rw [pw_one j]; lib_ring

theorem pw_comm (w : R) (n : Nat) : ∀ j : Nat, pw K (pw K w j) n = pw K (pw K w n) j
  | 0 => by
    show pw K K.one n = K.one
    exact pw_one K n
  | j + 1 => by
    show pw K (K.mul (pw K w j) w) n = K.mul (pw K (pw K w n) j) (pw K w n)
    rw [pw_mul K, pw_comm w n j]

/-- **all roots**: if w has exact order m + 1 and t^(m+1) = 1, then t cannot differ from every wʲ, j ≤ m. -/
theorem all_roots (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (w : R) (hw : w ≠ K.zero) (m : Nat)
    (hord : ∀ d, d + 1 < m + 1 → pw K w (d + 1) ≠ K.one) (hn : pw K w (m + 1) = K.one)
    (t : R) (ht : pw K t (m + 1) = K.one) (hnot : ∀ j, j < m + 1 → t ≠ pw K w j) : False := by
  have hd : Dist (t :: pows K w (m + 1)) :=
    ⟨fun s hs => by
      obtain ⟨j, hj, e⟩ := mem_pows K w s (m + 1) hs
      exact fun es => hnot j hj (es.symm.trans e),
     dist_pows K hK h10 w hw (m + 1) hord (m + 1) (Nat.le_refl _)⟩
  have hroot : ∀ r, YMChain.memL r (t :: pows K w (m + 1)) → evH K r (K.one :: Zl K m) = K.zero := by
    intro r hr
    rw [ev_xn K r m]
    cases hr with
    | inl e => rw [e, ht]; lib_ring
    | inr hr' =>
      obtain ⟨j, _, e⟩ := mem_pows K w r (m + 1) hr'
      rw [e, pw_comm K w (m + 1) j, hn, pw_one K j]; lib_ring
  have hl := root_bound K hK (m + 1) K.one (Zl K m) h10 (len_Zl K m) _ hd hroot
  have hlen : (t :: pows K w (m + 1)).length = m + 1 + 1 := by
    show (pows K w (m + 1)).length + 1 = m + 1 + 1
    exact congrArg (· + 1) (len_pows K w (m + 1))
  rw [hlen] at hl
  exact Nat.not_succ_le_self _ hl

/-- (aᵉ)ⁿ = a^(e·n). -/
theorem pw_pw (a : R) (e : Nat) : ∀ n : Nat, pw K (pw K a e) n = pw K a (e * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K (pw K a e) n) (pw K a e) = pw K a (e * n + e)
    rw [pw_pw a e n, HasseCM.pw_add' K a (e * n) e]

/-- **the power-residue symbol exists**: if a^(e(m+1)) = 1 (e.g. e(m+1) = p − 1, Fermat), then a^e is some wʲ, j ≤ m. -/
theorem symbol_root (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (w : R) (hw : w ≠ K.zero) (m : Nat)
    (hord : ∀ d, d + 1 < m + 1 → pw K w (d + 1) ≠ K.one) (hn : pw K w (m + 1) = K.one)
    (a : R) (e : Nat) (ha : pw K a (e * (m + 1)) = K.one) (hnot : ∀ j, j < m + 1 → pw K a e ≠ pw K w j) : False :=
  all_roots K hK h10 w hw m hord hn (pw K a e) (by rw [pw_pw K a e (m + 1)]; exact ha) hnot

/-- trichotomy on Nat by structural recursion. -/
theorem tri : ∀ j k : Nat, j = k ∨ Nat.le (j + 1) k ∨ Nat.le (k + 1) j
  | 0, 0 => Or.inl rfl
  | 0, k + 1 => Or.inr (Or.inl (Nat.succ_le_succ (Nat.zero_le k)))
  | j + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le j)))
  | j + 1, k + 1 =>
    match tri j k with
    | Or.inl e => Or.inl (congrArg (· + 1) e)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (Nat.succ_le_succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-- one direction of uniqueness: j < k < n gives wʲ ≠ wᵏ. -/
theorem lt_ne (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (w : R) (hw : w ≠ K.zero) (n : Nat)
    (hord : ∀ d, d + 1 < n → pw K w (d + 1) ≠ K.one) (j k : Nat) (hjk : Nat.le (j + 1) k) (hk : k < n) :
    pw K w j ≠ pw K w k := by
  obtain ⟨d, ek⟩ := lt_split j k hjk
  have hd : d + 1 < n := Nat.lt_of_le_of_lt (by rw [ek]; exact Nat.le_add_left (d + 1) j) hk
  rw [ek]
  exact RootSum.pow_ne K hK w hw h10 j d (hord d hd)

/-- **the symbol is unique**: wʲ = wᵏ with j, k < n (exact order n) forces j = k. -/
theorem sym_unique (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (w : R) (hw : w ≠ K.zero) (n : Nat)
    (hord : ∀ d, d + 1 < n → pw K w (d + 1) ≠ K.one) (j k : Nat) (hj : j < n) (hk : k < n)
    (e : pw K w j = pw K w k) : j = k :=
  match tri j k with
  | Or.inl h => h
  | Or.inr (Or.inl h) => absurd e (lt_ne K hK h10 w hw n hord j k h hk)
  | Or.inr (Or.inr h) => absurd e.symm (lt_ne K hK h10 w hw n hord k j h hj)

/-- **the symbol is multiplicative**: aᵉ = wⁱ, bᵉ = wʲ ⇒ (ab)ᵉ = w^(i+j). -/
theorem sym_mul (w a b : R) (e i j : Nat) (ha : pw K a e = pw K w i) (hb : pw K b e = pw K w j) :
    pw K (K.mul a b) e = pw K w (i + j) := by
  rw [pw_mul K, ha, hb, HasseCM.pw_add' K w i j]

end RootAll

#print axioms RootAll.len_Zl
#print axioms RootAll.ev_Zl
#print axioms RootAll.ev_xn
#print axioms RootAll.len_pows
#print axioms RootAll.mem_pows
#print axioms RootAll.lt_split
#print axioms RootAll.dist_pows
#print axioms RootAll.pw_one
#print axioms RootAll.pw_comm
#print axioms RootAll.all_roots
#print axioms RootAll.pw_pw
#print axioms RootAll.symbol_root
#print axioms RootAll.tri
#print axioms RootAll.lt_ne
#print axioms RootAll.sym_unique
#print axioms RootAll.sym_mul
