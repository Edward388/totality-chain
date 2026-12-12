/-
  hodge/QFamPrime.lean — T41 cycle 1011 (goal G612): the μ_q-orbit characters are indecomposable for every prime
  k > q + 1. For m = q k, 0 < a < k and the balanced character (QFam.qfam_bal)
    c = [a + i k (i < q)] ⊔ [L],   L = q k − q a,
  no split c = A ⊔ B has both parts balanced (qfam_indec). Proof with the unit t = 1 only:
    • every entry x has a pad p(x) with k ∣ x + p(x): p(a + i k) = k − a, p(L) = q a;
    • A balanced gives 2·ΣA = |A|·q k, so k ∣ 2·Σ_A p = 2(e·q a + s·(k − a)), e = #L in A ∈ {0, 1}, s = |A| − e;
    • e = 0: k ∣ 2 s (k − a) forces k ∣ s, impossible for 0 < s ≤ q < k;
      e = 1: k ∣ 2((q − s) a + s k) forces k ∣ q − s, impossible for 0 < q − s ≤ q < k.
  (Computed first: q ≤ 9, prime k < 30, all a.) This settles the conjecture G612 for k prime > q + 1.

  Lean 4 core plus hodge/QFam (gl), hodge/Q4Conv (splits_props, all_false, mem_flatMap_inv),
  hodge/APPairIrrGen (units_one), hodge/ModHand (mod_lt'), lib/Gcd (euclid_prime, IDv), hodge/BalAppend.
-/
import hodge.QFam
import hodge.Q4Conv
import hodge.APPairIrrGen
import hodge.QOddPair
import lib.IntRing

namespace QFamPrime
open Indecomp Q4Conv PermSum LibGcd

/-- Σ_{x ∈ A} g x -/
def gs (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: l => g x + gs g l

theorem gs_app (g : Nat → Nat) : ∀ (A B : List Nat), gs g (A ++ B) = gs g A + gs g B
  | [], B => (Nat.zero_add _).symm
  | x :: A, B => by show g x + gs g (A ++ B) = g x + gs g A + gs g B; rw [gs_app g A B, Nat.add_assoc]

/-- additivity over splits -/
theorem splits_gs (g : Nat → Nat) : ∀ (l A B : List Nat), (A, B) ∈ splits l → gs g A + gs g B = gs g l
  | [], A, B, h => by
    have e : (A, B) = ([], []) := by cases h with
      | head => rfl
      | tail _ h' => exact nomatch h'
    cases e; rfl
  | z :: l, A, B, h => by
    cases mem_flatMap_inv _ _ (splits l) h with
    | intro p hp =>
      have ih := splits_gs g l p.1 p.2 hp.1
      cases hp.2 with
      | head =>
        show g z + gs g p.1 + gs g p.2 = g z + gs g l
        rw [Nat.add_assoc, ih]
      | tail _ h2 => cases h2 with
        | head =>
          show gs g p.1 + (g z + gs g p.2) = g z + gs g l
          rw [← ih, Nat.add_left_comm]
        | tail _ h3 => exact nomatch h3

theorem len_app1 (x : Nat) : ∀ (l : List Nat), (l ++ [x]).length = l.length + 1
  | [] => rfl
  | _ :: l => by show (l ++ [x]).length + 1 = l.length + 1 + 1; rw [len_app1 x l]

theorem dvd_of_add (k X Y : Nat) (h1 : k ∣ X + Y) (h2 : k ∣ Y) : k ∣ X := by
  have i1 := idv_of_nat h1
  have i2 := idv_of_nat h2
  have i3 := idv_lin i1 i2 1 (-1)
  have e : (1 : Int) * Int.ofNat (X + Y) + (-1) * Int.ofNat Y = Int.ofNat X := by
    show (1 : Int) * (Int.ofNat X + Int.ofNat Y) + (-1) * Int.ofNat Y = Int.ofNat X
    lib_int
  rw [e] at i3
  exact idv_nat i3

theorem not_dvd_small {k x : Nat} (hx : 0 < x) (hxk : x < k) (h : k ∣ x) : False := QOddPair.not_dvd_small hx hxk h

section Fam
variable (q k a : Nat)

def L : Nat := q * k - q * a
def orb : List Nat := gl (fun i => a + i * k) q
def cc : List Nat := orb q k a ++ [L q k a]

/-- indicator of the last entry -/
def isL (x : Nat) : Nat := cond (Nat.beq x (L q k a)) 1 0
def notL (x : Nat) : Nat := cond (Nat.beq x (L q k a)) 0 1
def pad (x : Nat) : Nat := cond (Nat.beq x (L q k a)) (q * a) (k - a)

theorem L_add (hak : a < k) : L q k a + q * a = q * k := by
  show q * k - q * a + q * a = q * k
  have hle : q * a ≤ q * k := Nat.mul_le_mul_left q (Nat.le_of_lt hak)
  have ⟨d, hd⟩ := LibGcd.le_dest hle
  rw [hd, Nat.add_comm (q * a) d, ModHand.add_sub' d (q * a)]

theorem beq_false {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_self (x : Nat) : Nat.beq x x = true := by
  cases hb : Nat.beq x x with
  | true => rfl
  | false => exact absurd rfl (Nat.ne_of_beq_eq_false hb)

variable (hp : ∀ d, d ∣ k → d = 1 ∨ d = k) (hqk : q + 1 < k) (ha : 0 < a) (hak : a < k)

include hp hqk ha hak in
theorem orb_ne (i : Nat) (hi : i < q) : a + i * k ≠ L q k a := by
  intro e
  have h1 := L_add q k a hak
  rw [← e] at h1
  -- q = i + 1 + j
  have ⟨j, hj⟩ := LibGcd.le_dest (Nat.succ_le_of_lt hi)
  rw [hj] at h1
  have h1' : a + i * k + (i + 1 + j) * a = (i + 1 + j) * k := h1
  -- a + i k + (i+1+j) a = (i+1+j) k  ⇒  (i+1+j+1) a = (1+j) k
  have e2 : i * k + ((i + 1 + j + 1) * a) = i * k + ((1 + j) * k) := by
    calc i * k + ((i + 1 + j + 1) * a) = a + i * k + (i + 1 + j) * a := by lib_nat
      _ = (i + 1 + j) * k := h1'
      _ = i * k + ((1 + j) * k) := by lib_nat
  have e3 := BalAppend.add_cancel _ _ _ e2
  have hd : k ∣ (i + 1 + j + 1) * a := ⟨1 + j, by rw [e3, Nat.mul_comm]⟩
  cases euclid_prime hp hd with
  | inl h =>
    have hq1 : i + 1 + j + 1 = q + 1 := by rw [hj]
    rw [hq1] at h
    exact not_dvd_small (Nat.succ_pos q) hqk h
  | inr h => exact not_dvd_small ha hak h

theorem mem_cc (x : Nat) (hx : x ∈ cc q k a) : (∃ i, i < q ∧ a + i * k = x) ∨ x = L q k a := by
  cases mem_app_inv x _ _ hx with
  | inl h => exact Or.inl (gl_mem _ q x h)
  | inr h => cases h with
    | head => exact Or.inr rfl
    | tail _ h' => exact nomatch h'

include hp hqk ha hak in
theorem pad_dvd (x : Nat) (hx : x ∈ cc q k a) : k ∣ x + pad q k a x := by
  cases mem_cc q k a x hx with
  | inl h =>
    have ⟨i, hi, e⟩ := h
    have hne : x ≠ L q k a := by rw [← e]; exact orb_ne q k a hp hqk ha hak i hi
    show k ∣ x + cond (Nat.beq x (L q k a)) (q * a) (k - a)
    rw [beq_false hne, ← e]
    have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
    show k ∣ a + i * k + (k - a)
    rw [hd, Nat.add_comm a d, ModHand.add_sub' d a]
    exact ⟨i + 1, by lib_nat⟩
  | inr h =>
    show k ∣ x + cond (Nat.beq x (L q k a)) (q * a) (k - a)
    rw [h, beq_self, show cond true (q * a) (k - a) = q * a from rfl, L_add q k a hak]
    exact ⟨q, Nat.mul_comm _ _⟩

include hp hqk ha hak in
theorem sum_pad_dvd : ∀ (A : List Nat), (∀ x, x ∈ A → x ∈ cc q k a) → k ∣ gs (fun x => x) A + gs (pad q k a) A
  | [], _ => ⟨0, rfl⟩
  | x :: A, h => by
    have h1 := pad_dvd q k a hp hqk ha hak x (h x (List.Mem.head _))
    have h2 := sum_pad_dvd A (fun y hy => h y (List.Mem.tail _ hy))
    have e : gs (fun x => x) (x :: A) + gs (pad q k a) (x :: A)
        = (x + pad q k a x) + (gs (fun x => x) A + gs (pad q k a) A) := by
      show x + gs (fun x => x) A + (pad q k a x + gs (pad q k a) A) = _; lib_nat
    rw [e]; exact dvd_add' h1 h2

theorem pad_split : ∀ (A : List Nat),
    gs (pad q k a) A = gs (isL q k a) A * (q * a) + gs (notL q k a) A * (k - a)
  | [] => by show 0 = 0 * (q * a) + 0 * (k - a); lib_nat
  | x :: A => by
    show pad q k a x + gs (pad q k a) A = (isL q k a x + gs (isL q k a) A) * (q * a) + (notL q k a x + gs (notL q k a) A) * (k - a)
    rw [pad_split A]
    show cond (Nat.beq x (L q k a)) (q * a) (k - a) + _
      = (cond (Nat.beq x (L q k a)) 1 0 + _) * (q * a) + (cond (Nat.beq x (L q k a)) 0 1 + _) * (k - a)
    cases Nat.beq x (L q k a) with
    | true => show q * a + _ = (1 + _) * (q * a) + (0 + _) * (k - a); lib_nat
    | false => show k - a + _ = (0 + _) * (q * a) + (1 + _) * (k - a); lib_nat

theorem len_split : ∀ (A : List Nat), gs (isL q k a) A + gs (notL q k a) A = A.length
  | [] => rfl
  | x :: A => by
    show isL q k a x + gs (isL q k a) A + (notL q k a x + gs (notL q k a) A) = A.length + 1
    rw [← len_split A]
    show cond (Nat.beq x (L q k a)) 1 0 + _ + (cond (Nat.beq x (L q k a)) 0 1 + _) = _
    cases Nat.beq x (L q k a) with
    | true => show 1 + _ + (0 + _) = _; lib_nat
    | false => show 0 + _ + (1 + _) = _; lib_nat

include hp hqk ha hak in
theorem isL_cc : gs (isL q k a) (cc q k a) = 1 := by
  have orb0 : ∀ n, n ≤ q → gs (isL q k a) (gl (fun i => a + i * k) n) = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      show cond (Nat.beq (a + n * k) (L q k a)) 1 0 + gs (isL q k a) (gl (fun i => a + i * k) n) = 0
      rw [beq_false (orb_ne q k a hp hqk ha hak n hn), ih (Nat.le_of_succ_le hn)]
      rfl
  show gs (isL q k a) (gl (fun i => a + i * k) q ++ [L q k a]) = 1
  rw [gs_app, orb0 q (Nat.le_refl q)]
  show 0 + (cond (Nat.beq (L q k a) (L q k a)) 1 0 + 0) = 1
  rw [beq_self]
  rfl

theorem tsum_one (m : Nat) : ∀ (A : List Nat), (∀ x, x ∈ A → x < m) → tsum m 1 A = gs (fun x => x) A
  | [], _ => rfl
  | x :: A, h => by
    show (1 * x) % m + tsum m 1 A = x + gs (fun x => x) A
    rw [Nat.one_mul, ModHand.mod_lt' x m (h x (List.Mem.head _)), tsum_one m A (fun y hy => h y (List.Mem.tail _ hy))]

include ha hak in
theorem mem_lt (hq : 1 ≤ q) (x : Nat) (hx : x ∈ cc q k a) : x < q * k := by
  cases mem_cc q k a x hx with
  | inl h =>
    have ⟨i, hi, e⟩ := h
    rw [← e]
    have h1 : a + i * k < (i + 1) * k := by rw [Nat.succ_mul, Nat.add_comm (i * k) k]; exact Nat.add_lt_add_right hak _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))
  | inr h =>
    rw [h]
    have e := L_add q k a hak
    have hqa : 0 < q * a := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hq) ha
    rw [← e]; exact Nat.lt_add_of_pos_right hqa

include hp hqk ha hak in
/-- G612 for prime k > q + 1: the μ_q-orbit character is indecomposable -/
theorem qfam_indec (hq : 1 ≤ q) : indec (q * k) (cc q k a) = true := by
  cases hind : indec (q * k) (cc q k a) with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits (cc q k a)) hind with
    | intro sp hsp =>
      have hpr := splits_props (cc q k a) sp.1 sp.2 hsp.1
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal (q * k) sp.1 && bal (q * k) sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal (q * k) sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true =>
            -- qk = n + 2
            have hk3 : 2 ≤ q * k := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hq) hqk))
              (by have := Nat.mul_le_mul_right k hq; rw [Nat.one_mul] at this; exact this)
            have ⟨n, hn⟩ := LibGcd.le_dest hk3
            have hA' : bal (n + 2) sp.1 = true := by rw [Nat.add_comm n 2, ← hn]; exact hA
            have g1 := APPairIrrGen.units_one n
              (fun t => Nat.beq (tsum (n + 2) t sp.1 + tsum (n + 2) t sp.1) (sp.1.length * (n + 2))) hA'
            have eq1 := Nat.eq_of_beq_eq_true g1
            rw [show n + 2 = q * k by rw [hn, Nat.add_comm]] at eq1
            rw [tsum_one (q * k) sp.1 (fun x hx => mem_lt q k a ha hak hq x (hpr.2.1 x hx))] at eq1
            -- k ∣ 2 Σ pad
            have d1 := sum_pad_dvd q k a hp hqk ha hak sp.1 hpr.2.1
            have d2 : k ∣ (gs (fun x => x) sp.1 + gs (fun x => x) sp.1) + (gs (pad q k a) sp.1 + gs (pad q k a) sp.1) := by
              have := dvd_add' d1 d1
              rw [show gs (fun x => x) sp.1 + gs (pad q k a) sp.1 + (gs (fun x => x) sp.1 + gs (pad q k a) sp.1)
                = (gs (fun x => x) sp.1 + gs (fun x => x) sp.1) + (gs (pad q k a) sp.1 + gs (pad q k a) sp.1) by lib_nat] at this
              exact this
            have d3 : k ∣ gs (fun x => x) sp.1 + gs (fun x => x) sp.1 := ⟨sp.1.length * q, by rw [eq1]; lib_nat⟩
            have d4 := dvd_of_add k _ _ (by rw [Nat.add_comm] at d2; exact d2) d3
            -- counts
            have hsum := splits_gs (isL q k a) (cc q k a) sp.1 sp.2 hsp.1
            rw [isL_cc q k a hp hqk ha hak] at hsum
            have hlen := len_split q k a sp.1
            have hlc : (cc q k a).length = q + 1 := by
              show (gl (fun i => a + i * k) q ++ [L q k a]).length = q + 1
              rw [len_app1, gl_len]
            have hAB := hpr.1
            rw [hlc] at hAB
            rw [pad_split q k a sp.1] at d4
            have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
            have hka : k - a = d := by rw [hd, Nat.add_comm a d, ModHand.add_sub' d a]
            rw [hka] at d4
            -- B nonempty: |A| ≤ q; A nonempty: |A| ≥ 1
            have hBpos : 1 ≤ sp.2.length := by
              cases hB0 : sp.2 with
              | nil => rw [hB0] at h2; exact nomatch h2
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hApos : 1 ≤ sp.1.length := by
              cases hA0 : sp.1 with
              | nil => rw [hA0] at h1; exact nomatch h1
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hAq : sp.1.length ≤ q := by
              have : sp.1.length + 1 ≤ sp.1.length + sp.2.length := Nat.add_le_add_left hBpos _
              rw [hAB] at this; exact Nat.le_of_succ_le_succ this
            have hk2 : ¬ (k ∣ 2) := fun h => not_dvd_small (Nat.succ_pos 1)
              (Nat.lt_of_le_of_lt (Nat.succ_le_succ hq) hqk) h
            generalize he : gs (isL q k a) sp.1 = e at hsum hlen d4
            generalize hs : gs (notL q k a) sp.1 = s at hlen d4
            cases e with
            | zero =>
              -- k ∣ 2 s d with 0 < s ≤ q < k, 0 < d < k
              have hs' : s = sp.1.length := by rw [← hlen]; exact (Nat.zero_add s).symm
              have e5 : 0 * (q * a) + s * d + (0 * (q * a) + s * d) = 2 * (s * d) := by lib_nat
              rw [e5] at d4
              cases euclid_prime hp d4 with
              | inl h => exact hk2 h
              | inr h => cases euclid_prime hp h with
                | inl h' =>
                  rw [hs'] at h'
                  exact not_dvd_small (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hApos)
                    (Nat.lt_of_le_of_lt hAq (Nat.lt_trans (Nat.lt_succ_self q) hqk)) h'
                | inr h' =>
                  have dpos : 0 < d := by
                    cases d with
                    | zero => rw [Nat.add_zero] at hd; rw [hd] at hak; exact absurd hak (Nat.lt_irrefl a)
                    | succ d => exact Nat.succ_pos d
                  have dlt : d < k := by rw [hd]; exact Nat.lt_add_of_pos_left ha
                  exact not_dvd_small dpos dlt h'
            | succ e' =>
              cases e' with
              | succ e'' =>
                -- e ≥ 2 contradicts e_A + e_B = 1
                have : 2 ≤ 1 := by rw [← hsum]; exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le e''))) (Nat.le_add_right _ _)
                exact absurd this (Nat.not_succ_le_self 1)
              | zero =>
                -- e = 1, s = |A| − 1 ≤ q − 1: q = s + r with r ≥ 1
                have hsq : s + 1 ≤ q := by
                  have : 1 + s = sp.1.length := hlen
                  rw [Nat.add_comm] at this; rw [this]; exact hAq
                have ⟨r, hr⟩ := LibGcd.le_dest hsq
                -- 2(q a + s d) = 2((r+1) a) + 2 s k
                have e6 : (0 + 1) * (q * a) + s * d + ((0 + 1) * (q * a) + s * d) = 2 * ((r + 1) * a) + (2 * s) * k := by
                  rw [hr, hd]; lib_nat
                rw [e6] at d4
                have d5 := dvd_of_add k _ _ d4 ⟨2 * s, Nat.mul_comm _ _⟩
                cases euclid_prime hp d5 with
                | inl h => exact hk2 h
                | inr h => cases euclid_prime hp h with
                  | inl h' =>
                    have rle : r + 1 ≤ q := by
                      rw [hr, show s + 1 + r = (r + 1) + s by lib_nat]; exact Nat.le_add_right _ _
                    exact not_dvd_small (Nat.succ_pos r) (Nat.lt_of_le_of_lt rle (Nat.lt_trans (Nat.lt_succ_self q) hqk)) h'
                  | inr h' => exact not_dvd_small ha hak h'

end Fam

end QFamPrime

#print axioms QFamPrime.splits_gs
#print axioms QFamPrime.dvd_of_add
#print axioms QFamPrime.orb_ne
#print axioms QFamPrime.pad_dvd
#print axioms QFamPrime.sum_pad_dvd
#print axioms QFamPrime.pad_split
#print axioms QFamPrime.len_split
#print axioms QFamPrime.isL_cc
#print axioms QFamPrime.tsum_one
#print axioms QFamPrime.mem_lt
#print axioms QFamPrime.qfam_indec
