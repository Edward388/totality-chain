/-
  lib/acc/AccMod3Accept.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 138: the acceptance side
  for the prime 3. If a sum of AND gates over the first n variables is divisible by 3 exactly when AND_n is true
  (a MOD_3 gate accepting at 0 over AND gates computes AND_n), then twice the largest fan-in is at least n
  (mod3_acc_deg). Fermat for 3 (s ≡ 0 or s^2 ≡ 1, tri/fermat3) turns the representation into 1 − s^2 ≡ AND_n, and
  AccMultiDeg.and_deg forces degree n. With AccModAccept.acc_lb (splitting gives only n+1 gates on this side) this
  is the prime case of wall W33; for the composite modulus 6 no such Fermat step exists.
    andB, andS, fan, sumP, zero_Z, ev_andS, deg_andS, ev_zero', deg_sumP, z_sub, deg_sub, triN, tri,
    not_dv3, fermat3, ev_one, fan_none, mod3_acc_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMultiDeg

namespace LibAccMod3Accept
open LibAccModFlip LibAccModOr LibAccModOrQ LibAccMultiUniq LibAccMultiDeg

/-- AND of the variables i < k with S i. -/
def andB (S x : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => (!S k || x k) && andB S x k

def andS (S : Nat → Bool) : (k : Nat) → MP k
  | 0 => (1 : Int)
  | k + 1 => match S k with
    | true => (zero k, andS S k)
    | false => (andS S k, zero k)

def fan (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => match S k with
    | true => fan S k + 1
    | false => fan S k

def sumP (k : Nat) : List (Nat → Bool) → MP k
  | [] => zero k
  | S :: l => add k (andS S k) (sumP k l)

theorem zero_Z : ∀ k, Z k (zero k)
  | 0 => rfl
  | k + 1 => ⟨zero_Z k, zero_Z k⟩

theorem ev_zero' (x : Nat → Bool) (k : Nat) : ev k (zero k) x = 0 := ev_zero x k

theorem ev_andS (S x : Nat → Bool) : ∀ k, ev k (andS S k) x = ind (andB S x k)
  | 0 => rfl
  | k + 1 => by
    match h : S k with
    | true =>
      have e : andS S (k + 1) = (zero k, andS S k) := by
        show (match S k with | true => (zero k, andS S k) | false => (andS S k, zero k)) = _
        rw [h]
      have e2 : andB S x (k + 1) = (x k && andB S x k) := by
        show ((!S k || x k) && andB S x k) = _
        rw [h]
        rfl
      rw [e, e2, ind_and]
      show ev k (zero k) x + ind (x k) * ev k (andS S k) x = ind (x k) * ind (andB S x k)
      rw [ev_zero x k, ev_andS S x k]
      generalize ind (x k) = a
      generalize ind (andB S x k) = b
      lib_int
    | false =>
      have e : andS S (k + 1) = (andS S k, zero k) := by
        show (match S k with | true => (zero k, andS S k) | false => (andS S k, zero k)) = _
        rw [h]
      have e2 : andB S x (k + 1) = andB S x k := by
        show ((!S k || x k) && andB S x k) = _
        rw [h]
        rfl
      rw [e, e2]
      show ev k (andS S k) x + ind (x k) * ev k (zero k) x = ind (andB S x k)
      rw [ev_zero x k, ev_andS S x k]
      generalize ind (x k) = a
      generalize ind (andB S x k) = b
      lib_int

theorem deg_andS (S : Nat → Bool) : ∀ k, Deg k (fan S k) (andS S k)
  | 0 => trivial
  | k + 1 => by
    match h : S k with
    | true =>
      have e : andS S (k + 1) = (zero k, andS S k) := by
        show (match S k with | true => (zero k, andS S k) | false => (andS S k, zero k)) = _
        rw [h]
      have ef : fan S (k + 1) = fan S k + 1 := by
        show (match S k with | true => fan S k + 1 | false => fan S k) = _
        rw [h]
      rw [e, ef]
      exact ⟨z_deg k _ _ (zero_Z k), deg_andS S k⟩
    | false =>
      have e : andS S (k + 1) = (andS S k, zero k) := by
        show (match S k with | true => (zero k, andS S k) | false => (andS S k, zero k)) = _
        rw [h]
      have ef : fan S (k + 1) = fan S k := by
        show (match S k with | true => fan S k + 1 | false => fan S k) = _
        rw [h]
      rw [e, ef]
      match hf : fan S k with
      | 0 =>
        have d := deg_andS S k
        rw [hf] at d
        exact ⟨d, zero_Z k⟩
      | f + 1 =>
        have d := deg_andS S k
        rw [hf] at d
        exact ⟨d, z_deg k f _ (zero_Z k)⟩

theorem deg_sumP (k d : Nat) : ∀ gs : List (Nat → Bool), (∀ S, S ∈ gs → fan S k ≤ d) → Deg k d (sumP k gs)
  | [], _ => z_deg k d _ (zero_Z k)
  | S :: l, h => deg_add k d _ _ (deg_mono k _ d _ (deg_andS S k) (h S (List.Mem.head _)))
      (deg_sumP k d l (fun T hT => h T (List.Mem.tail _ hT)))

theorem z_sub : ∀ k (a b : MP k), Z k a → Z k b → Z k (sub k a b)
  | 0, a, b, ha, hb => by
    show @Eq Int (Int.sub a b) 0
    have ea : @Eq Int a 0 := ha
    have eb : @Eq Int b 0 := hb
    rw [ea, eb]
    rfl
  | k + 1, a, b, ha, hb => ⟨z_sub k a.1 b.1 ha.1 hb.1, z_sub k a.2 b.2 ha.2 hb.2⟩

theorem deg_sub : ∀ k d (a b : MP k), Deg k d a → Deg k d b → Deg k d (sub k a b)
  | 0, _, _, _, _, _ => trivial
  | k + 1, 0, a, b, ha, hb => ⟨deg_sub k 0 a.1 b.1 ha.1 hb.1, z_sub k a.2 b.2 ha.2 hb.2⟩
  | k + 1, d + 1, a, b, ha, hb => ⟨deg_sub k (d + 1) a.1 b.1 ha.1 hb.1, deg_sub k d a.2 b.2 ha.2 hb.2⟩

theorem triN : ∀ n : Nat, ∃ t : Nat, n = 3 * t ∨ n = 3 * t + 1 ∨ n = 3 * t + 2
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => match triN n with
    | ⟨t, Or.inl h⟩ => ⟨t, Or.inr (Or.inl (by rw [h]))⟩
    | ⟨t, Or.inr (Or.inl h)⟩ => ⟨t, Or.inr (Or.inr (by rw [h]))⟩
    | ⟨t, Or.inr (Or.inr h)⟩ => ⟨t + 1, Or.inl (by rw [h]; generalize t = u; lib_nat)⟩

theorem tri : ∀ s : Int, ∃ t : Int, s = 3 * t ∨ s = 3 * t + 1 ∨ s = 3 * t + 2
  | .ofNat n => match triN n with
    | ⟨t, Or.inl h⟩ => ⟨.ofNat t, Or.inl (by rw [h]; rfl)⟩
    | ⟨t, Or.inr (Or.inl h)⟩ => ⟨.ofNat t, Or.inr (Or.inl (by rw [h]; rfl))⟩
    | ⟨t, Or.inr (Or.inr h)⟩ => ⟨.ofNat t, Or.inr (Or.inr (by rw [h]; rfl))⟩
  | .negSucc n => match triN n with
    | ⟨t, Or.inl h⟩ => ⟨0 - Int.ofNat t - 1, Or.inr (Or.inr (by
        have e : Int.negSucc n = 0 - Int.ofNat (n + 1) := rfl
        rw [e, h]
        have e3 : Int.ofNat (3 * t + 1) = 3 * Int.ofNat t + 1 := rfl
        rw [e3]
        generalize Int.ofNat t = u
        lib_int))⟩
    | ⟨t, Or.inr (Or.inl h)⟩ => ⟨0 - Int.ofNat t - 1, Or.inr (Or.inl (by
        have e : Int.negSucc n = 0 - Int.ofNat (n + 1) := rfl
        rw [e, h]
        have e3 : Int.ofNat (3 * t + 1 + 1) = 3 * Int.ofNat t + 2 := rfl
        rw [e3]
        generalize Int.ofNat t = u
        lib_int))⟩
    | ⟨t, Or.inr (Or.inr h)⟩ => ⟨0 - Int.ofNat t - 1, Or.inl (by
        have e : Int.negSucc n = 0 - Int.ofNat (n + 1) := rfl
        rw [e, h]
        have e3 : Int.ofNat (3 * t + 2 + 1) = 3 * Int.ofNat t + 3 := rfl
        rw [e3]
        generalize Int.ofNat t = u
        lib_int)⟩

theorem not_dv3 : ¬ Dv 3 (0 - 1) := fun ⟨t, ht⟩ =>
  match t, ht with
  | .ofNat _, h => Int.noConfusion h
  | .negSucc _, h => Nat.noConfusion (Int.negSucc.inj h)

theorem fermat3 (s : Int) (h : ¬ Dv 3 s) : Dv 3 (s * s - 1) :=
  match tri s with
  | ⟨t, Or.inl e⟩ => absurd ⟨t, e⟩ h
  | ⟨t, Or.inr (Or.inl e)⟩ => ⟨3 * t * t + 2 * t, by rw [e]; lib_int⟩
  | ⟨t, Or.inr (Or.inr e)⟩ => ⟨3 * t * t + 4 * t + 1, by rw [e]; lib_int⟩

theorem ev_one (x : Nat → Bool) : ∀ k, ev k (andS (fun _ => false) k) x = 1
  | 0 => rfl
  | k + 1 => by
    show ev k (andS (fun _ => false) k) x + ind (x k) * ev k (zero k) x = 1
    rw [ev_zero x k, ev_one x k]
    generalize ind (x k) = a
    lib_int

theorem fan_none : ∀ k, fan (fun _ => false) k = 0
  | 0 => rfl
  | k + 1 => fan_none k

/-- **MOD_3 over AND, acceptance side: twice the fan-in is at least n.** -/
theorem mod3_acc_deg (n d : Nat) (gs : List (Nat → Bool)) (hf : ∀ S, S ∈ gs → fan S n ≤ d)
    (H : ∀ x, Dv 3 (ev n (sumP n gs) x) ↔ andN x n = true) : n ≤ d + d := by
  have hdeg : Deg n (d + d) (sub n (andS (fun _ => false) n) (mul n (sumP n gs) (sumP n gs))) := by
    have h1 := deg_andS (fun _ => false) n
    rw [fan_none] at h1
    exact deg_sub n (d + d) _ _ (deg_mono n 0 (d + d) _ h1 (Nat.zero_le _))
      (deg_mul n d d _ _ (deg_sumP n d gs hf) (deg_sumP n d gs hf))
  refine and_deg 3 not_dv3 n (d + d) _ (fun x => ?_) hdeg
  rw [ev_sub, ev_mul, ev_one]
  match ha : andN x n with
  | true =>
    match (H x).mpr ha with
    | ⟨t, ht⟩ => exact ⟨0 - 3 * t * t, by
        show 1 - ev n (sumP n gs) x * ev n (sumP n gs) x - 1 = 3 * (0 - 3 * t * t)
        rw [ht]
        lib_int⟩
  | false =>
    have hn : ¬ Dv 3 (ev n (sumP n gs) x) := fun hd => Bool.noConfusion (ha.symm.trans ((H x).mp hd))
    match fermat3 _ hn with
    | ⟨t, ht⟩ => exact ⟨0 - t, by
        show 1 - ev n (sumP n gs) x * ev n (sumP n gs) x - 0 = 3 * (0 - t)
        have e : 1 - ev n (sumP n gs) x * ev n (sumP n gs) x - 0 =
            0 - (ev n (sumP n gs) x * ev n (sumP n gs) x - 1) := by
          generalize ev n (sumP n gs) x = s
          lib_int
        rw [e, ht]
        lib_int⟩

end LibAccMod3Accept

#print axioms LibAccMod3Accept.zero_Z
#print axioms LibAccMod3Accept.ev_zero'
#print axioms LibAccMod3Accept.ev_andS
#print axioms LibAccMod3Accept.deg_andS
#print axioms LibAccMod3Accept.deg_sumP
#print axioms LibAccMod3Accept.z_sub
#print axioms LibAccMod3Accept.deg_sub
#print axioms LibAccMod3Accept.triN
#print axioms LibAccMod3Accept.tri
#print axioms LibAccMod3Accept.not_dv3
#print axioms LibAccMod3Accept.fermat3
#print axioms LibAccMod3Accept.ev_one
#print axioms LibAccMod3Accept.fan_none
#print axioms LibAccMod3Accept.mod3_acc_deg
