/-
  hodge/QuarticParity.lean — T41 (goal G529b-c): the odd quartic character factor of the Maillet determinant is
  nonzero for p ≡ 5 (mod 8), by parity. A marking s of 0, …, p − 1 that is symmetric (s a = s b when a + b = p),
  with s 0 = false and k marked elements, has
    sym_sum       2·Σ_{a<p, s a} a = p·k
  (pair a with p − a). For p = 8q + 5 and k = 4q + 2 (the quadratic residues, or the non-residues, since −1 is a
  residue) the sum is (8q + 5)(2q + 1), odd:
    quart_odd     Σ_{a<p, s a} a = 2(8q² + 9q + 2) + 1.
  For the odd quartic χ (χ² = Legendre symbol) Re Σ aχ(a) ≡ Σ_{residues} a and Im Σ aχ(a) ≡ Σ_{non-residues} a
  (mod 2), so both are odd: Σ aχ(a) has (1 + i)-adic valuation exactly 1, in particular ≠ 0 (Kamiak check
  tools/b1chi_val.py: valuation 1 for all 109 primes p ≡ 5 (mod 8) below 3000). Lean 4 core plus hodge/RealCharParity.
-/
import hodge.RealCharParity

namespace QuarticParity
open RealCharParity

/-- Σ_{a<n} f a over Nat -/
def ns (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ns f n + f n

theorem ns_add (f g : Nat → Nat) : ∀ n, ns (fun a => f a + g a) n = ns f n + ns g n
  | 0 => rfl
  | n + 1 => by
    show ns (fun a => f a + g a) n + (f n + g n) = (ns f n + f n) + (ns g n + g n)
    rw [ns_add f g n]
    exact NatNorm.sound [ns f n, ns g n, f n, g n]
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

theorem ns_congr (f g : Nat → Nat) (h : ∀ a, f a = g a) : ∀ n, ns f n = ns g n
  | 0 => rfl
  | n + 1 => by
    show ns f n + f n = ns g n + g n
    rw [ns_congr f g h n, h n]

theorem ns_shift (f : Nat → Nat) : ∀ m, ns f (m + 1) = f 0 + ns (fun a => f (a + 1)) m
  | 0 => by show 0 + f 0 = f 0 + 0; exact Nat.zero_add (f 0)
  | m + 1 => by
    show ns f (m + 1) + f (m + 1) = f 0 + (ns (fun a => f (a + 1)) m + f (m + 1))
    rw [ns_shift f m, Nat.add_assoc]

theorem ns_rev : ∀ (m : Nat) (g g' : Nat → Nat), (∀ i j, i + j + 1 = m → g i = g' j) → ns g m = ns g' m
  | 0, _, _, _ => rfl
  | m + 1, g, g', h => by
    rw [ns_shift g' m]
    have ih := ns_rev m g (fun j => g' (j + 1)) (fun i j hij => h i (j + 1) (congrArg (· + 1) hij))
    have h0 : g m = g' 0 := h m 0 rfl
    show ns g m + g m = g' 0 + ns (fun i => g' (i + 1)) m
    rw [ih, h0, Nat.add_comm]

/-- number of marked a < n -/
def cnt (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt s n + cond (s n) 1 0

theorem ns_congr_lt (f g : Nat → Nat) : ∀ n, (∀ a, a < n → f a = g a) → ns f n = ns g n
  | 0, _ => rfl
  | n + 1, h => by
    show ns f n + f n = ns g n + g n
    rw [ns_congr_lt f g n (fun a ha => h a (Nat.lt_succ_of_lt ha)), h n (Nat.lt_succ_self n)]

/-- predecessor and m − j by recursion (no Nat.sub lemmas) -/
def pr : Nat → Nat
  | 0 => 0
  | k + 1 => k

def rs (m : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => pr (rs m j)

theorem rs_add (m : Nat) : ∀ j, j ≤ m → rs m j + j = m
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := rs_add m j (Nat.le_of_succ_le hj)
    show pr (rs m j) + (j + 1) = m
    cases e : rs m j with
    | zero =>
      rw [e, Nat.zero_add] at ih
      rw [ih] at hj
      exact absurd hj (Nat.not_succ_le_self m)
    | succ k =>
      rw [e] at ih
      show k + (j + 1) = m
      rw [← ih]
      exact NatNorm.sound [k, j] (.add (.var 0) (.add (.var 1) (.lit 1))) (.add (.add (.var 0) (.lit 1)) (.var 1)) rfl

theorem cnt_ns (s : Nat → Bool) : ∀ n, cnt s n = ns (fun a => cond (s a) 1 0) n
  | 0 => rfl
  | n + 1 => by show cnt s n + _ = ns _ n + _; rw [cnt_ns s n]

theorem sp_ns (s : Nat → Bool) : ∀ n, sp s n = ns (fun a => cond (s a) a 0) n
  | 0 => rfl
  | n + 1 => by show sp s n + _ = ns _ n + _; rw [sp_ns s n]

theorem ns_mul (c : Nat) (f : Nat → Nat) : ∀ n, ns (fun a => c * f a) n = c * ns f n
  | 0 => rfl
  | n + 1 => by
    show ns (fun a => c * f a) n + c * f n = c * (ns f n + f n)
    rw [ns_mul c f n, Nat.left_distrib]

/-- **Symmetric markings**: 2·Σ_{a<p, s a} a = p·#{a < p : s a} (p = m + 1, s 0 = false, s a = s b for a + b = p). -/
theorem sym_sum (s : Nat → Bool) (m : Nat) (h0 : s 0 = false) (hs : ∀ a b, a + b = m + 1 → s a = s b) :
    2 * sp s (m + 1) = (m + 1) * cnt s (m + 1) := by
  rw [sp_ns, cnt_ns, ns_shift, ns_shift, h0]
  show 2 * (0 + ns (fun a => cond (s (a + 1)) (a + 1) 0) m) = (m + 1) * (0 + ns (fun a => cond (s (a + 1)) 1 0) m)
  rw [Nat.zero_add, Nat.zero_add, Nat.two_mul]
  -- the reversed copy
  have rev : ns (fun a => cond (s (a + 1)) (a + 1) 0) m = ns (fun j => cond (s (rs m j)) (rs m j) 0) m :=
    ns_rev m _ _ (fun i j hij => by
      have hj : j ≤ m := by rw [← hij, Nat.add_right_comm]; exact Nat.le_add_left j (i + 1)
      have r := rs_add m j hj
      have r' : rs m j + j = i + 1 + j := r.trans (by rw [← hij]; exact Nat.add_right_comm i j 1)
      have e : rs m j = i + 1 := cancel_r j _ _ r'
      show cond (s (i + 1)) (i + 1) 0 = cond (s (rs m j)) (rs m j) 0
      rw [e])
  conv => lhs; rhs; rw [rev]
  rw [← ns_add, ← ns_mul]
  refine ns_congr_lt _ _ m (fun i hi => ?_)
  have r := rs_add m i (Nat.le_of_lt hi)
  have pair : rs m i + (i + 1) = m + 1 := by rw [← Nat.add_assoc, r]
  have sy : s (rs m i) = s (i + 1) := hs _ _ pair
  show cond (s (i + 1)) (i + 1) 0 + cond (s (rs m i)) (rs m i) 0 = (m + 1) * cond (s (i + 1)) 1 0
  rw [sy]
  cases s (i + 1) with
  | true =>
    show (i + 1) + rs m i = (m + 1) * 1
    rw [Nat.mul_one, Nat.add_comm (i + 1) (rs m i), pair]
  | false => rfl

/-- **Parity for p = 8q + 5**: k = 4q + 2 marked ⇒ Σ_{a<p, s a} a is odd. -/
theorem quart_odd (s : Nat → Bool) (q : Nat) (h0 : s 0 = false)
    (hs : ∀ a b, a + b = (8 * q + 4) + 1 → s a = s b) (hk : cnt s ((8 * q + 4) + 1) = 4 * q + 2) :
    sp s ((8 * q + 4) + 1) = 2 * (8 * q * q + 9 * q + 2) + 1 := by
  have e := sym_sum s (8 * q + 4) h0 hs
  rw [hk] at e
  have f : (8 * q + 4 + 1) * (4 * q + 2) = 2 * (2 * (8 * q * q + 9 * q + 2) + 1) :=
    NatNorm.sound [q]
      (.mul (.add (.add (.mul (.lit 8) (.var 0)) (.lit 4)) (.lit 1)) (.add (.mul (.lit 4) (.var 0)) (.lit 2)))
      (.mul (.lit 2) (.add (.mul (.lit 2) (.add (.add (.mul (.mul (.lit 8) (.var 0)) (.var 0)) (.mul (.lit 9) (.var 0))) (.lit 2))) (.lit 1))) rfl
  rw [f] at e
  exact TorsionImage.half_cancel _ _ e

/-- **The quartic factor is nonzero**: if the residues split into the parts χ = 1 and χ = −1 (sums x, y with
    x + y = Σ_{residues} a), then x ≠ y, i.e. Re Σ aχ(a) = x − y ≠ 0 (the same for the non-residues and Im). -/
theorem quart_ne (s : Nat → Bool) (q x y : Nat) (h0 : s 0 = false)
    (hs : ∀ a b, a + b = (8 * q + 4) + 1 → s a = s b) (hk : cnt s ((8 * q + 4) + 1) = 4 * q + 2)
    (hxy : x + y = sp s ((8 * q + 4) + 1)) : x ≠ y := fun h => by
  rw [quart_odd s q h0 hs hk, h, ← Nat.two_mul] at hxy
  exact TorsionImage.odd_ne_even _ _ hxy.symm

end QuarticParity

#print axioms QuarticParity.ns_add
#print axioms QuarticParity.ns_congr
#print axioms QuarticParity.ns_shift
#print axioms QuarticParity.ns_rev
#print axioms QuarticParity.ns_congr_lt
#print axioms QuarticParity.rs_add
#print axioms QuarticParity.cnt_ns
#print axioms QuarticParity.sp_ns
#print axioms QuarticParity.ns_mul
#print axioms QuarticParity.sym_sum
#print axioms QuarticParity.quart_odd
#print axioms QuarticParity.quart_ne
