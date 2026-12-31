/-
  lib/OddCharHalf.lean — T46 shared library (agent2 request: B_{1,chi} ≠ 0 for odd characters): the half-sum relation.

  Let p = 2q+1 and chi : Nat → R (any commutative ring) with
    odd    chi a = −chi b   whenever a + b = p,
    two    chi (b+b) = x2 · chi b   (x2 plays the role of chi 2).
  With S = Σ_{a=1}^{2q} a·chi a  (= p·B_{1,chi}),  B = Σ_{b=1}^{q} b·chi b,  H = Σ_{b=1}^{q} chi b:
    half_rel     S = 2B − pH                       (pair a with p − a)
    even_odd     S = x2·(4B − pH)                  (split a into even 2b and odd p − 2b)
    s_rel        S = 2·x2·S + x2·p·H,   i.e.  S(1 − 2 chi 2) = chi 2 · p · H
  so S ≠ 0 ⇔ H ≠ 0 (no division needed). For ±1-valued chi (quadratic character) with q odd, H is a sum of q odd terms:
    h_parity     H = q − 2k for some k
    quad_ne      over Int: q odd, chi(b) = ±1 (1 ≤ b ≤ q), x2 ≠ 0 ⇒ S ≠ 0   (B_{1,chi} ≠ 0 for p ≡ 3 mod 4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibOddCharHalf
open DetChain LibRing

section Gen
variable {R : Type} (K : CRing R)

/-- sm f n = Σ_{i<n} f i. -/
def sm (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sm f n) (f n)

theorem sm_ext (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → sm K f n = sm K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sm K f n) (f n) = K.add (sm K g n) (g n)
    rw [sm_ext f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sm_lin (a b : R) (u v : Nat → R) : ∀ n,
    sm K (fun i => K.add (K.mul a (u i)) (K.mul b (v i))) n = K.add (K.mul a (sm K u n)) (K.mul b (sm K v n))
  | 0 => by show K.zero = K.add (K.mul a K.zero) (K.mul b K.zero); lib_ring
  | n + 1 => by
    show K.add (sm K (fun i => K.add (K.mul a (u i)) (K.mul b (v i))) n) (K.add (K.mul a (u n)) (K.mul b (v n)))
      = K.add (K.mul a (K.add (sm K u n) (u n))) (K.mul b (K.add (sm K v n) (v n)))
    rw [sm_lin a b u v n]; lib_ring

theorem sm_add (f : Nat → R) (m : Nat) : ∀ n, sm K f (m + n) = K.add (sm K f m) (sm K (fun i => f (m + i)) n)
  | 0 => by show sm K f m = K.add (sm K f m) K.zero; lib_ring
  | n + 1 => by
    show K.add (sm K f (m + n)) (f (m + n)) = K.add (sm K f m) (K.add (sm K (fun i => f (m + i)) n) (f (m + n)))
    rw [sm_add f m n]; lib_ring

theorem sm_shift (g : Nat → R) : ∀ n, sm K g (n + 1) = K.add (g 0) (sm K (fun i => g (i + 1)) n)
  | 0 => by show K.add K.zero (g 0) = K.add (g 0) K.zero; lib_ring
  | n + 1 => by
    show K.add (sm K g (n + 1)) (g (n + 1)) = K.add (g 0) (K.add (sm K (fun i => g (i + 1)) n) (g (n + 1)))
    rw [sm_shift g n]; lib_ring

/-- Reversal: if g i = f j whenever i + j + 1 = n, the two sums agree. -/
theorem sm_rev : ∀ n (f g : Nat → R), (∀ i j, i + j + 1 = n → g i = f j) → sm K g n = sm K f n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [sm_shift K g n]
    show K.add (g 0) (sm K (fun i => g (i + 1)) n) = K.add (sm K f n) (f n)
    have h0 : g 0 = f n := h 0 n (by rw [Nat.zero_add])
    have h1 : sm K (fun i => g (i + 1)) n = sm K f n :=
      sm_rev n f (fun i => g (i + 1)) (fun i j hij => h (i + 1) j (by rw [Nat.add_right_comm i 1 j, hij]))
    rw [h0, h1]; lib_ring

theorem sm_pair (f : Nat → R) : ∀ q, sm K f (q + q) = sm K (fun c => K.add (f (c + c)) (f (c + c + 1))) q
  | 0 => rfl
  | q + 1 => by
    have e : q + 1 + (q + 1) = q + q + 1 + 1 := congrArg (· + 1) (Nat.succ_add q q)
    rw [e]
    show K.add (K.add (sm K f (q + q)) (f (q + q))) (f (q + q + 1))
      = K.add (sm K (fun c => K.add (f (c + c)) (f (c + c + 1))) q) (K.add (f (q + q)) (f (q + q + 1)))
    rw [sm_pair f q]; lib_ring

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]; lib_ring

/-- The terms a·chi(a) for a = i+1. -/
def term (chi : Nat → R) (i : Nat) : R := K.mul (castN K (i + 1)) (chi (i + 1))

/-- S = Σ_{a=1}^{2q} a chi a. -/
def S (chi : Nat → R) (q : Nat) : R := sm K (term K chi) (q + q)
/-- B = Σ_{b=1}^{q} b chi b. -/
def B (chi : Nat → R) (q : Nat) : R := sm K (term K chi) q
/-- H = Σ_{b=1}^{q} chi b. -/
def H (chi : Nat → R) (q : Nat) : R := sm K (fun j => chi (j + 1)) q

theorem idx1 {q i j : Nat} (h : i + j + 1 = q) : q + i + 1 + (j + 1) = q + q + 1 := by
  rw [← h]; lib_nat

theorem idx2 {q c j : Nat} (h : c + j + 1 = q) : c + c + 1 + (j + 1 + (j + 1)) = q + q + 1 := by
  rw [← h]; lib_nat

theorem half_rel (chi : Nat → R) (q : Nat) (hodd : ∀ a b, a + b = q + q + 1 → chi a = K.neg (chi b)) :
    S K chi q = K.add (K.add (B K chi q) (B K chi q)) (K.neg (K.mul (castN K (q + q + 1)) (H K chi q))) := by
  unfold S
  rw [sm_add K (term K chi) q q]
  have hr : sm K (fun i => term K chi (q + i)) q
      = sm K (fun j => K.add (K.mul K.one (term K chi j)) (K.mul (K.neg (castN K (q + q + 1))) (chi (j + 1)))) q := by
    apply sm_rev K q
    intro i j hij
    have e := idx1 hij
    show K.mul (castN K (q + i + 1)) (chi (q + i + 1))
      = K.add (K.mul K.one (K.mul (castN K (j + 1)) (chi (j + 1)))) (K.mul (K.neg (castN K (q + q + 1))) (chi (j + 1)))
    rw [hodd _ _ e, ← e, castN_add K (q + i + 1) (j + 1)]
    lib_ring
  rw [hr, sm_lin K]
  unfold B H
  lib_ring

theorem even_odd (chi : Nat → R) (x2 : R) (q : Nat) (hodd : ∀ a b, a + b = q + q + 1 → chi a = K.neg (chi b))
    (htwo : ∀ b, chi (b + b) = K.mul x2 (chi b)) :
    S K chi q = K.mul x2 (K.add (K.mul (castN K 4) (B K chi q)) (K.neg (K.mul (castN K (q + q + 1)) (H K chi q)))) := by
  unfold S
  rw [sm_pair K (term K chi) q]
  have hs : sm K (fun c => K.add (term K chi (c + c)) (term K chi (c + c + 1))) q
      = K.add (K.mul K.one (sm K (fun c => term K chi (c + c)) q)) (K.mul K.one (sm K (fun c => term K chi (c + c + 1)) q)) := by
    rw [← sm_lin K]
    apply sm_ext; intro i _; lib_ring
  rw [hs]
  have hev : sm K (fun c => term K chi (c + c + 1)) q
      = sm K (fun j => K.add (K.mul (K.add x2 x2) (term K chi j)) (K.mul K.zero (chi (j + 1)))) q := by
    apply sm_ext; intro c _
    have e : c + c + 1 + 1 = c + 1 + (c + 1) := by lib_nat
    show K.mul (castN K (c + c + 1 + 1)) (chi (c + c + 1 + 1))
      = K.add (K.mul (K.add x2 x2) (K.mul (castN K (c + 1)) (chi (c + 1)))) (K.mul K.zero (chi (c + 1)))
    rw [e, htwo, castN_add K (c + 1) (c + 1)]
    lib_ring
  have hod : sm K (fun c => term K chi (c + c)) q
      = sm K (fun j => K.add (K.mul (K.add x2 x2) (term K chi j)) (K.mul (K.neg (K.mul x2 (castN K (q + q + 1)))) (chi (j + 1)))) q := by
    apply sm_rev K q
    intro c j hcj
    have e := idx2 hcj
    show K.mul (castN K (c + c + 1)) (chi (c + c + 1))
      = K.add (K.mul (K.add x2 x2) (K.mul (castN K (j + 1)) (chi (j + 1)))) (K.mul (K.neg (K.mul x2 (castN K (q + q + 1)))) (chi (j + 1)))
    rw [hodd _ _ e, htwo, ← e, castN_add K (c + c + 1) (j + 1 + (j + 1)), castN_add K (j + 1) (j + 1)]
    lib_ring
  rw [hev, hod, sm_lin K, sm_lin K]
  unfold B H
  show _ = K.mul x2 (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) _) _)
  lib_ring

/-- The half-sum relation S = 2·chi(2)·S + chi(2)·p·H, i.e. S·(1 − 2 chi 2) = chi 2 · p · H. -/
theorem s_rel (chi : Nat → R) (x2 : R) (q : Nat) (hodd : ∀ a b, a + b = q + q + 1 → chi a = K.neg (chi b))
    (htwo : ∀ b, chi (b + b) = K.mul x2 (chi b)) :
    S K chi q = K.add (K.mul (K.add x2 x2) (S K chi q)) (K.mul x2 (K.mul (castN K (q + q + 1)) (H K chi q))) := by
  have h1 := half_rel K chi q hodd
  have h2 := even_odd K chi x2 q hodd htwo
  generalize S K chi q = s at h1 h2 ⊢
  generalize B K chi q = b at h1 h2
  generalize H K chi q = h at h1 h2 ⊢
  generalize castN K (q + q + 1) = P at h1 h2 ⊢
  rw [h2]
  calc K.mul x2 (K.add (K.mul (castN K 4) b) (K.neg (K.mul P h)))
      = K.add (K.mul (K.add x2 x2) (K.add (K.add b b) (K.neg (K.mul P h)))) (K.mul x2 (K.mul P h)) := by
        show K.mul x2 (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) b) _) = _
        lib_ring
    _ = _ := by rw [← h1, ← h2]

/-- For a ±1-valued chi on 1..q, H = q − 2k. -/
theorem h_parity (chi : Nat → R) : ∀ n, (∀ j, j < n → chi (j + 1) = K.one ∨ chi (j + 1) = K.neg K.one) →
    ∃ k, H K chi n = K.add (castN K n) (K.neg (castN K (k + k)))
  | 0, _ => ⟨0, by show K.zero = K.add K.zero (K.neg K.zero); lib_ring⟩
  | n + 1, h => by
    obtain ⟨k, hk⟩ := h_parity chi n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    show ∃ k, K.add (H K chi n) (chi (n + 1)) = K.add (K.add K.one (castN K n)) (K.neg (castN K (k + k)))
    cases h n (Nat.lt_succ_self n) with
    | inl h1 => exact ⟨k, by rw [hk, h1]; lib_ring⟩
    | inr h1 =>
      refine ⟨k + 1, ?_⟩
      have e : k + 1 + (k + 1) = k + k + 1 + 1 := congrArg (· + 1) (Nat.succ_add k k)
      rw [hk, h1, e]
      show _ = K.add (K.add K.one (castN K n)) (K.neg (K.add K.one (K.add K.one (castN K (k + k)))))
      lib_ring

end Gen

/-! ## Integer case: quadratic characters with p ≡ 3 mod 4 -/

open LibInt

theorem castN_int : ∀ n : Nat, castN intR n = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show Int.add 1 (castN intR n) = Int.ofNat (n + 1)
    rw [castN_int n]
    show Int.ofNat (1 + n) = Int.ofNat (n + 1)
    rw [Nat.add_comm]

def ev : Nat → Bool
  | 0 => true
  | n + 1 => !ev n

theorem ev_dbl : ∀ k, ev (k + k) = true
  | 0 => rfl
  | k + 1 => by
    have e : k + 1 + (k + 1) = k + k + 1 + 1 := congrArg (· + 1) (Nat.succ_add k k)
    rw [e]
    show (!(!ev (k + k))) = true
    rw [ev_dbl k]; rfl

theorem odd_ne_dbl (t k : Nat) (h : t + t + 1 = k + k) : False := by
  have h1 : ev (t + t + 1) = ev (k + k) := congrArg ev h
  rw [ev_dbl k] at h1
  have h2 : ev (t + t + 1) = false := by show (!ev (t + t)) = false; rw [ev_dbl t]; rfl
  rw [h2] at h1
  exact Bool.noConfusion h1

/-- B_{1,chi} ≠ 0 for a ±1-valued odd chi mod p = 2q+1 with q odd (p ≡ 3 mod 4): S = Σ_{a=1}^{p−1} a chi a ≠ 0. -/
theorem quad_ne (chi : Nat → Int) (x2 : Int) (t : Nat)
    (hodd : ∀ a b, a + b = (t + t + 1) + (t + t + 1) + 1 → chi a = -(chi b))
    (htwo : ∀ b, chi (b + b) = x2 * chi b) (hx2 : x2 ≠ 0)
    (hpm : ∀ j, j < t + t + 1 → chi (j + 1) = 1 ∨ chi (j + 1) = -1) :
    S intR chi (t + t + 1) ≠ 0 := by
  intro hS
  have hr := s_rel intR chi x2 (t + t + 1) hodd htwo
  rw [hS] at hr
  have h0 : intR.mul x2 (intR.mul (castN intR (t + t + 1 + (t + t + 1) + 1)) (H intR chi (t + t + 1))) = intR.zero := by
    generalize intR.mul x2 (intR.mul (castN intR (t + t + 1 + (t + t + 1) + 1)) (H intR chi (t + t + 1))) = y at hr ⊢
    calc y = intR.add (intR.mul (intR.add x2 x2) 0) y := by
            show y = Int.add (Int.mul (Int.add x2 x2) 0) y; lib_int
      _ = 0 := hr.symm
  cases int_noZD _ _ h0 with
  | inl h => exact hx2 h
  | inr h =>
    cases int_noZD _ _ h with
    | inl hp =>
      rw [castN_int] at hp
      exact Nat.noConfusion (Int.ofNat.inj hp)
    | inr hH =>
      obtain ⟨k, hk⟩ := h_parity intR chi (t + t + 1) hpm
      rw [hH] at hk
      have e : castN intR (t + t + 1) = castN intR (k + k) := by
        generalize castN intR (t + t + 1) = u at hk ⊢
        generalize castN intR (k + k) = v at hk ⊢
        calc u = intR.add (intR.add u (intR.neg v)) v := by
                show u = Int.add (Int.add u (Int.neg v)) v; lib_int
          _ = intR.add intR.zero v := by rw [← hk]
          _ = v := by show Int.add 0 v = v; lib_int
      rw [castN_int, castN_int] at e
      exact odd_ne_dbl t k (Int.ofNat.inj e)

end LibOddCharHalf

#print axioms LibOddCharHalf.sm_rev
#print axioms LibOddCharHalf.sm_pair
#print axioms LibOddCharHalf.half_rel
#print axioms LibOddCharHalf.even_odd
#print axioms LibOddCharHalf.s_rel
#print axioms LibOddCharHalf.h_parity
#print axioms LibOddCharHalf.quad_ne

#print axioms LibOddCharHalf.sm_ext
#print axioms LibOddCharHalf.sm_lin
#print axioms LibOddCharHalf.sm_add
#print axioms LibOddCharHalf.sm_shift
#print axioms LibOddCharHalf.castN_add
#print axioms LibOddCharHalf.idx1
#print axioms LibOddCharHalf.idx2
#print axioms LibOddCharHalf.castN_int
#print axioms LibOddCharHalf.ev_dbl
#print axioms LibOddCharHalf.odd_ne_dbl
