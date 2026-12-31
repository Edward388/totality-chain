/-
  lib/Quat11Enum.lean — T46 shared library (G2177, for agent1 T51/G4 theta coefficients r(n) and Brandt matrices):
  a proved enumeration of the elements of norm n of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1).
    twelve_en           12·en(a, b) = 11a² + (a + 6b)²
    rng K               the integers −K … K;  mem_rng: |z| ≤ K ⇒ z ∈ rng K
    pairs, mem_pairs    product list and its membership (own recursion, no List library lemmas)
    flt, mem_flt, flt_sound   Bool filter: x ∈ l, p x ⇒ x ∈ flt p l;  x ∈ flt p l ⇒ p x
    normL n K           the elements of norm n in the box [−K, K]⁴
    abs_le              11|a|² ≤ 12n < 11(K + 1)² ⇒ |a| ≤ K
    complete            en(a, b) + en(d, e) = n, 12n < 11(K + 1)² ⇒ x ∈ normL n K
    sound               x ∈ normL n K ⇒ en + en = n
    r2, r3              normL 2 1 and normL 3 1 have 4 and 8 elements (decide)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Units

namespace LibQuat11Enum
open LibQuat11Units

theorem twelve_en (a b : Int) : 12 * en a b = 11 * (a * a) + (a + 6 * b) * (a + 6 * b) := by
  unfold en; lib_int

def rng : Nat → List Int
  | 0 => [0]
  | k + 1 => ((k + 1 : Nat) : Int) :: (-((k + 1 : Nat) : Int)) :: rng k

theorem abs_eq : ∀ {z : Int} {m : Nat}, z.natAbs = m → z = (m : Int) ∨ z = -(m : Int)
  | .ofNat _, _, h => Or.inl (by rw [← h]; rfl)
  | .negSucc _, _, h => Or.inr (by rw [← h]; rfl)

theorem mem_rng : ∀ (K : Nat) {z : Int}, z.natAbs ≤ K → z ∈ rng K
  | 0, z, h => by
    have : z.natAbs = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [abs_zero this]; exact List.Mem.head _
  | K + 1, z, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      cases abs_eq e with
      | inl p => rw [p]; exact List.Mem.head _
      | inr p => rw [p]; exact List.Mem.tail _ (List.Mem.head _)
    | inr l => exact List.Mem.tail _ (List.Mem.tail _ (mem_rng K (Nat.le_of_lt_succ l)))

def row {A B : Type} (a : A) : List B → List (A × B)
  | [] => []
  | b :: m => (a, b) :: row a m

def pairs {A B : Type} : List A → List B → List (A × B)
  | [], _ => []
  | a :: l, m => row a m ++ pairs l m

theorem mem_appL {X : Type} {x : X} {l : List X} (m : List X) (h : x ∈ l) : x ∈ l ++ m := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem mem_appR {X : Type} {x : X} (m : List X) : ∀ (l : List X), x ∈ m → x ∈ l ++ m
  | [], h => h
  | _ :: l, h => List.Mem.tail _ (mem_appR m l h)

theorem mem_row {A B : Type} (a : A) {b : B} {m : List B} (h : b ∈ m) : (a, b) ∈ row a m := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem mem_pairs {A B : Type} {a : A} {b : B} {l : List A} (m : List B) (ha : a ∈ l) (hb : b ∈ m) :
    (a, b) ∈ pairs l m := by
  induction ha with
  | head l => exact mem_appL _ (mem_row a hb)
  | tail c _ ih => exact mem_appR _ (row c m) ih

def flt {X : Type} (p : X → Bool) : List X → List X
  | [] => []
  | x :: l => cond (p x) (x :: flt p l) (flt p l)

theorem mem_flt {X : Type} (p : X → Bool) {x : X} {l : List X} (h : x ∈ l) (hp : p x = true) : x ∈ flt p l := by
  induction h with
  | head l => show x ∈ cond (p x) (x :: flt p l) (flt p l); rw [hp]; exact List.Mem.head _
  | tail y _ ih =>
    show x ∈ cond (p y) (y :: flt p _) (flt p _)
    cases p y with
    | true => exact List.Mem.tail _ ih
    | false => exact ih

theorem flt_sound {X : Type} (p : X → Bool) {x : X} : ∀ {l : List X}, x ∈ flt p l → p x = true
  | [], h => nomatch h
  | y :: l, h => by
    have h' : x ∈ cond (p y) (y :: flt p l) (flt p l) := h
    cases hy : p y with
    | true =>
      rw [hy] at h'
      cases h' with
      | head => exact hy
      | tail _ t => exact flt_sound p t
    | false => rw [hy] at h'; exact flt_sound p h'

abbrev El := (Int × Int) × (Int × Int)

def nB (n : Int) (x : El) : Bool := decide (en x.1.1 x.1.2 + en x.2.1 x.2.2 = n)

def normL (n : Int) (K : Nat) : List El := flt (nB n) (pairs (pairs (rng K) (rng K)) (pairs (rng K) (rng K)))

theorem abs_le {A K n : Nat} (h : 11 * (A * A) ≤ 12 * n) (hK : 12 * n < 11 * ((K + 1) * (K + 1))) : A ≤ K := by
  cases Nat.lt_or_ge K A with
  | inl l =>
    have h1 : (K + 1) * (K + 1) ≤ A * A := Nat.mul_le_mul l l
    have h2 : 11 * ((K + 1) * (K + 1)) ≤ 11 * (A * A) := Nat.mul_le_mul (Nat.le_refl 11) h1
    exact absurd (Nat.lt_of_lt_of_le hK (Nat.le_trans h2 h)) (Nat.lt_irrefl _)
  | inr g => exact g

/-- the Nat identity behind all four coordinate bounds -/
theorem split12 {a b d e : Int} {n : Nat} (h : en a b + en d e = Int.ofNat n) :
    11 * (a.natAbs * a.natAbs) + (a + 6 * b).natAbs * (a + 6 * b).natAbs
      + (11 * (d.natAbs * d.natAbs) + (d + 6 * e).natAbs * (d + 6 * e).natAbs) = 12 * n
    ∧ (2 * a + b).natAbs * (2 * a + b).natAbs + 11 * (b.natAbs * b.natAbs)
      + ((2 * d + e).natAbs * (2 * d + e).natAbs + 11 * (e.natAbs * e.natAbs)) = 4 * n := by
  constructor
  · have h12 : 11 * (a * a) + (a + 6 * b) * (a + 6 * b) + (11 * (d * d) + (d + 6 * e) * (d + 6 * e)) = Int.ofNat (12 * n) := by
      rw [← twelve_en, ← twelve_en, show 12 * en a b + 12 * en d e = 12 * (en a b + en d e) by lib_int, h]; rfl
    rw [sqc a, sqc (a + 6 * b), sqc d, sqc (d + 6 * e)] at h12
    exact ofNat_inj h12
  · have h4 : (2 * a + b) * (2 * a + b) + 11 * (b * b) + ((2 * d + e) * (2 * d + e) + 11 * (e * e)) = Int.ofNat (4 * n) := by
      rw [← four_en, ← four_en, show 4 * en a b + 4 * en d e = 4 * (en a b + en d e) by lib_int, h]; rfl
    rw [sqc (2 * a + b), sqc b, sqc (2 * d + e), sqc e] at h4
    exact ofNat_inj h4

/-- **Completeness: every element of norm n lies in normL n K.** -/
theorem complete {a b d e : Int} {n K : Nat} (h : en a b + en d e = Int.ofNat n)
    (hK : 12 * n < 11 * ((K + 1) * (K + 1))) : ((a, b), (d, e)) ∈ normL (Int.ofNat n) K := by
  obtain ⟨h12, h4⟩ := split12 h
  have k4 : 4 * n ≤ 12 * n := Nat.mul_le_mul (by decide) (Nat.le_refl n)
  generalize hA : a.natAbs * a.natAbs = A at h12
  generalize hB : b.natAbs * b.natAbs = B at h4
  generalize hD : d.natAbs * d.natAbs = D at h12
  generalize hE : e.natAbs * e.natAbs = E at h4
  generalize (a + 6 * b).natAbs * (a + 6 * b).natAbs = X at h12
  generalize (d + 6 * e).natAbs * (d + 6 * e).natAbs = Y at h12
  generalize (2 * a + b).natAbs * (2 * a + b).natAbs = P at h4
  generalize (2 * d + e).natAbs * (2 * d + e).natAbs = R at h4
  have ba : a.natAbs ≤ K := abs_le (by rw [hA]; exact Nat.le.intro (k := X + (11 * D + Y)) (by rw [← h12]; lib_nat)) hK
  have bd : d.natAbs ≤ K := abs_le (by rw [hD]; exact Nat.le.intro (k := 11 * A + X + Y) (by rw [← h12]; lib_nat)) hK
  have bb : b.natAbs ≤ K := abs_le (by rw [hB]; exact Nat.le_trans (Nat.le.intro (k := P + (R + 11 * E)) (by rw [← h4]; lib_nat)) k4) hK
  have be : e.natAbs ≤ K := abs_le (by rw [hE]; exact Nat.le_trans (Nat.le.intro (k := P + 11 * B + R) (by rw [← h4]; lib_nat)) k4) hK
  exact mem_flt _ (mem_pairs _ (mem_pairs _ (mem_rng K ba) (mem_rng K bb)) (mem_pairs _ (mem_rng K bd) (mem_rng K be)))
    (decide_eq_true h)

/-- **Soundness.** -/
theorem sound {x : El} {n : Int} {K : Nat} (h : x ∈ normL n K) : en x.1.1 x.1.2 + en x.2.1 x.2.2 = n :=
  of_decide_eq_true (flt_sound (nB n) h)

theorem r2 : (normL 2 1).length = 4 := by decide
theorem r3 : (normL 3 1).length = 8 := by decide
theorem bound2 : 12 * 2 < 11 * ((1 + 1) * (1 + 1)) := by decide
theorem bound3 : 12 * 3 < 11 * ((1 + 1) * (1 + 1)) := by decide

end LibQuat11Enum

#print axioms LibQuat11Enum.mem_rng
#print axioms LibQuat11Enum.mem_pairs
#print axioms LibQuat11Enum.mem_flt
#print axioms LibQuat11Enum.flt_sound
#print axioms LibQuat11Enum.abs_le
#print axioms LibQuat11Enum.complete
#print axioms LibQuat11Enum.sound
#print axioms LibQuat11Enum.r2
#print axioms LibQuat11Enum.r3

#print axioms LibQuat11Enum.twelve_en
#print axioms LibQuat11Enum.abs_eq
#print axioms LibQuat11Enum.mem_appL
#print axioms LibQuat11Enum.mem_appR
#print axioms LibQuat11Enum.mem_row
#print axioms LibQuat11Enum.split12
#print axioms LibQuat11Enum.bound2
#print axioms LibQuat11Enum.bound3
