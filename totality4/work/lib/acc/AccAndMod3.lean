/-
  lib/acc/AccAndMod3.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 143: AND of MOD_3 gates.
  Each gate accepts when the number of false variables in its set S_j is divisible by 3. If the AND of k such gates
  computes AND_n, then n ≤ 2k (and_mod3): the product of the factors 1 − s_j^2 is ≡ AND_n modulo 3 (Fermat for 3)
  and has degree 2k, so AccMultiDeg.and_deg applies. The exact minima computed in andmod.py (q = 3: ⌈n/2⌉ for
  n ≤ 8) meet this bound; for the modulus 6 the computed minima are 1 for n ≤ 5 and 2 for n = 6, 7, 8 (AccModLit).
    constP, litP, cntS, gP, prodP, ev_constP, deg_constP, ind_neg, ev_litP, deg_litP, ev_gP, deg_gP, ev_prodP, deg_prodP,
    fac3, prodL, and_mod3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModLit

namespace LibAccAndMod3
open LibAccModFlip LibAccModOr LibAccModOrQ LibAccMultiUniq LibAccMultiDeg LibAccMod3Accept

def constP (c : Int) : (k : Nat) → MP k
  | 0 => c
  | k + 1 => (constP c k, zero k)

/-- the number of false variables i < k with S i, as a polynomial of degree 1. -/
def litP (S : Nat → Bool) : (k : Nat) → MP k
  | 0 => (0 : Int)
  | k + 1 => match S k with
    | true => (add k (litP S k) (constP 1 k), constP (-1) k)
    | false => (litP S k, zero k)

def cntS (S x : Nat → Bool) : Nat → Int
  | 0 => 0
  | k + 1 => match S k with
    | true => cntS S x k + ind (!x k)
    | false => cntS S x k

def gP (S : Nat → Bool) (k : Nat) : MP k := sub k (constP 1 k) (mul k (litP S k) (litP S k))

def prodP (k : Nat) : List (Nat → Bool) → MP k
  | [] => constP 1 k
  | S :: l => mul k (gP S k) (prodP k l)

theorem ev_constP (c : Int) (x : Nat → Bool) : ∀ k, ev k (constP c k) x = c
  | 0 => rfl
  | k + 1 => by
    show ev k (constP c k) x + ind (x k) * ev k (zero k) x = c
    rw [ev_constP c x k, ev_zero x k]
    generalize ind (x k) = v
    lib_int

theorem deg_constP (c : Int) : ∀ k, Deg k 0 (constP c k)
  | 0 => trivial
  | k + 1 => ⟨deg_constP c k, zero_Z k⟩

theorem ind_neg (b : Bool) : (1 : Int) + ind b * (-1) = ind (!b) := by
  cases b <;> rfl

theorem ev_litP (S x : Nat → Bool) : ∀ k, ev k (litP S k) x = cntS S x k
  | 0 => rfl
  | k + 1 => by
    match h : S k with
    | true =>
      have e : litP S (k + 1) = (add k (litP S k) (constP 1 k), constP (-1) k) := by
        show (match S k with
          | true => (add k (litP S k) (constP 1 k), constP (-1) k)
          | false => (litP S k, zero k)) = _
        rw [h]
      have e2 : cntS S x (k + 1) = cntS S x k + ind (!x k) := by
        show (match S k with | true => cntS S x k + ind (!x k) | false => cntS S x k) = _
        rw [h]
      rw [e, e2]
      show ev k (add k (litP S k) (constP 1 k)) x + ind (x k) * ev k (constP (-1) k) x = cntS S x k + ind (!x k)
      rw [ev_add, ev_litP S x k, ev_constP, ev_constP]
      rw [← ind_neg (x k)]
      generalize ind (x k) = v
      generalize cntS S x k = a
      lib_int
    | false =>
      have e : litP S (k + 1) = (litP S k, zero k) := by
        show (match S k with
          | true => (add k (litP S k) (constP 1 k), constP (-1) k)
          | false => (litP S k, zero k)) = _
        rw [h]
      have e2 : cntS S x (k + 1) = cntS S x k := by
        show (match S k with | true => cntS S x k + ind (!x k) | false => cntS S x k) = _
        rw [h]
      rw [e, e2]
      show ev k (litP S k) x + ind (x k) * ev k (zero k) x = cntS S x k
      rw [ev_litP S x k, ev_zero x k]
      generalize ind (x k) = v
      generalize cntS S x k = a
      lib_int

theorem deg_litP (S : Nat → Bool) : ∀ k, Deg k 1 (litP S k)
  | 0 => trivial
  | k + 1 => by
    match h : S k with
    | true =>
      have e : litP S (k + 1) = (add k (litP S k) (constP 1 k), constP (-1) k) := by
        show (match S k with
          | true => (add k (litP S k) (constP 1 k), constP (-1) k)
          | false => (litP S k, zero k)) = _
        rw [h]
      rw [e]
      exact ⟨deg_add k 1 _ _ (deg_litP S k) (deg_mono k 0 1 _ (deg_constP 1 k) (Nat.zero_le 1)), deg_constP (-1) k⟩
    | false =>
      have e : litP S (k + 1) = (litP S k, zero k) := by
        show (match S k with
          | true => (add k (litP S k) (constP 1 k), constP (-1) k)
          | false => (litP S k, zero k)) = _
        rw [h]
      rw [e]
      exact ⟨deg_litP S k, z_deg k 0 _ (zero_Z k)⟩

theorem ev_gP (S x : Nat → Bool) (k : Nat) : ev k (gP S k) x = 1 - cntS S x k * cntS S x k := by
  show ev k (sub k (constP 1 k) (mul k (litP S k) (litP S k))) x = _
  rw [ev_sub, ev_mul, ev_constP, ev_litP]

theorem deg_gP (S : Nat → Bool) (k : Nat) : Deg k 2 (gP S k) :=
  deg_sub k 2 _ _ (deg_mono k 0 2 _ (deg_constP 1 k) (Nat.zero_le 2)) (deg_mul k 1 1 _ _ (deg_litP S k) (deg_litP S k))

theorem ev_prodP (x : Nat → Bool) (k : Nat) : ∀ gs, ev k (prodP k gs) x =
    gs.foldr (fun S r => (1 - cntS S x k * cntS S x k) * r) 1
  | [] => ev_constP 1 x k
  | S :: l => by
    show ev k (mul k (gP S k) (prodP k l)) x = (1 - cntS S x k * cntS S x k) * l.foldr (fun S r => (1 - cntS S x k * cntS S x k) * r) 1
    rw [ev_mul, ev_gP, ev_prodP x k l]

theorem deg_prodP (k : Nat) : ∀ gs : List (Nat → Bool), Deg k (2 * gs.length) (prodP k gs)
  | [] => deg_constP 1 k
  | S :: l => by
    have e : 2 * (S :: l).length = 2 + 2 * l.length := by
      show 2 * (l.length + 1) = 2 + 2 * l.length
      generalize l.length = a
      lib_nat
    rw [e]
    exact deg_mul k 2 (2 * l.length) _ _ (deg_gP S k) (deg_prodP k l)

/-- one factor 1 − s^2 modulo 3: 1 when 3 divides s, 0 otherwise. -/
theorem fac3 (s : Int) : (Dv 3 s ∧ Dv 3 (1 - s * s - 1)) ∨ (¬ Dv 3 s ∧ Dv 3 (1 - s * s)) :=
  match tri s with
  | ⟨t, Or.inl e⟩ => Or.inl ⟨⟨t, e⟩, ⟨0 - 3 * t * t, by rw [e]; lib_int⟩⟩
  | ⟨t, Or.inr e⟩ =>
    have hn : ¬ Dv 3 s := fun ⟨u, hu⟩ => not_dv3 (match e with
      | Or.inl e1 => ⟨t - u, by
          have : (0 : Int) - 1 = 3 * t - s := by rw [e1]; lib_int
          rw [this, hu]; lib_int⟩
      | Or.inr e2 => ⟨u - t - 1, by
          have : (0 : Int) - 1 = s - 3 * t - 3 := by rw [e2]; lib_int
          rw [this, hu]; lib_int⟩)
    Or.inr ⟨hn, match fermat3 s hn with
      | ⟨u, hu⟩ => ⟨0 - u, by
          have : 1 - s * s = 0 - (s * s - 1) := by lib_int
          rw [this, hu]; lib_int⟩⟩

theorem prodL (x : Nat → Bool) (k : Nat) : ∀ gs : List (Nat → Bool),
    (Dv 3 (ev k (prodP k gs) x - 1) ∧ ∀ S, S ∈ gs → Dv 3 (cntS S x k)) ∨
    (Dv 3 (ev k (prodP k gs) x) ∧ ∃ S, S ∈ gs ∧ ¬ Dv 3 (cntS S x k))
  | [] => Or.inl ⟨⟨0, by show ev k (constP 1 k) x - 1 = 3 * 0; rw [ev_constP]; rfl⟩, fun _ h => nomatch h⟩
  | S :: l => by
    have em : ev k (prodP k (S :: l)) x = ev k (gP S k) x * ev k (prodP k l) x := ev_mul x k _ _
    rw [em, ev_gP]
    match fac3 (cntS S x k), prodL x k l with
    | Or.inl ⟨hs, ⟨a, ha⟩⟩, Or.inl ⟨⟨b, hb⟩, hl⟩ =>
      exact Or.inl ⟨⟨3 * a * b + a + b, by
          have e1 : 1 - cntS S x k * cntS S x k = 3 * a + 1 := by
            have : 1 - cntS S x k * cntS S x k = (1 - cntS S x k * cntS S x k - 1) + 1 := by lib_int
            rw [this, ha]
          have e2 : ev k (prodP k l) x = 3 * b + 1 := by
            have : ev k (prodP k l) x = (ev k (prodP k l) x - 1) + 1 := by lib_int
            rw [this, hb]
          rw [e1, e2]; lib_int⟩,
        fun T hT => match hT with
          | List.Mem.head _ => hs
          | List.Mem.tail _ h => hl T h⟩
    | Or.inl ⟨_, ⟨a, ha⟩⟩, Or.inr ⟨⟨b, hb⟩, ⟨T, hT, hn⟩⟩ =>
      exact Or.inr ⟨⟨(3 * a + 1) * b, by
          have e1 : 1 - cntS S x k * cntS S x k = 3 * a + 1 := by
            have : 1 - cntS S x k * cntS S x k = (1 - cntS S x k * cntS S x k - 1) + 1 := by lib_int
            rw [this, ha]
          rw [e1, hb]; lib_int⟩, ⟨T, List.Mem.tail _ hT, hn⟩⟩
    | Or.inr ⟨hn, ⟨a, ha⟩⟩, _ =>
      exact Or.inr ⟨⟨a * ev k (prodP k l) x, by rw [ha]; lib_int⟩, ⟨S, List.Mem.head _, hn⟩⟩

/-- **AND of k MOD_3 gates computing AND_n needs n ≤ 2k.** -/
theorem and_mod3 (n : Nat) (gs : List (Nat → Bool))
    (H : ∀ x, (∀ S, S ∈ gs → Dv 3 (cntS S x n)) ↔ andN x n = true) : n ≤ 2 * gs.length := by
  refine and_deg 3 not_dv3 n (2 * gs.length) (prodP n gs) (fun x => ?_) (deg_prodP n gs)
  match ha : andN x n, prodL x n gs with
  | true, Or.inl ⟨hp, _⟩ => exact hp
  | true, Or.inr ⟨_, ⟨S, hS, hn⟩⟩ => exact absurd ((H x).mpr ha S hS) hn
  | false, Or.inl ⟨_, hall⟩ => exact Bool.noConfusion (ha.symm.trans ((H x).mp hall))
  | false, Or.inr ⟨⟨a, hp⟩, _⟩ => exact ⟨a, by
      show ev n (prodP n gs) x - 0 = 3 * a
      rw [hp]; lib_int⟩

end LibAccAndMod3

#print axioms LibAccAndMod3.ev_constP
#print axioms LibAccAndMod3.deg_constP
#print axioms LibAccAndMod3.ind_neg
#print axioms LibAccAndMod3.ev_litP
#print axioms LibAccAndMod3.deg_litP
#print axioms LibAccAndMod3.ev_gP
#print axioms LibAccAndMod3.deg_gP
#print axioms LibAccAndMod3.ev_prodP
#print axioms LibAccAndMod3.deg_prodP
#print axioms LibAccAndMod3.fac3
#print axioms LibAccAndMod3.prodL
#print axioms LibAccAndMod3.and_mod3
