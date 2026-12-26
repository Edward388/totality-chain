/-
  lib/acc/AccZeroSum.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 149: explicit zero-sum
  subsets from the polynomial method. Items b < N carry natural weights w j b for k gates. For a prime-type modulus
  q = m+1 with a factor polynomial G j of degree d that is ≡ 1 when gate j's weighted count of chosen items is
  divisible by q and ≡ 0 otherwise, if d·k < N then a nonempty chosen set (x b = false) with every count divisible
  by q is produced (zs): the product of the factors would otherwise be ≡ AND_N (and_deg), and AccBitSearch.search
  turns the contrapositive into a witness. Instances: q = 3 with 1 − s² (zs3, N > 2k) and q = 2 with 1 − s
  (zs2, N > k).
    cntW, litW, prodG, allZ, ev_litW, deg_litW, deg_prodG, prodL, dv_of_md, md_of_dv, allZ_true, allZ_of,
    cntW_loc, andN_loc, allZ_loc, andN_false, cntW_zero, zs, duoN, duo, not_dv2, fac2, zs3, zs2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBitSearch

namespace LibAccZeroSum
open LibMod LibAccModOr LibAccModOrQ LibAccMultiUniq LibAccMultiDeg LibAccMod3Accept LibAccAndMod3 LibAccBitSearch

/-- weighted count of the chosen items b < N (x b = false). -/
def cntW (w : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => cntW w x b + (match x b with | true => 0 | false => w b)

def litW (w : Nat → Nat) : (k : Nat) → MP k
  | 0 => (0 : Int)
  | k + 1 => (add k (litW w k) (constP (Int.ofNat (w k)) k), constP (0 - Int.ofNat (w k)) k)

def prodG {N : Nat} (G : Nat → MP N) : Nat → MP N
  | 0 => constP 1 N
  | j + 1 => mul N (G j) (prodG G j)

def allZ (m : Nat) (w : Nat → Nat → Nat) (x : Nat → Bool) (N : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => Nat.beq (md (m + 1) (cntW (w j) x N)) 0 && allZ m w x N j

theorem ev_litW (w : Nat → Nat) (x : Nat → Bool) : ∀ k, ev k (litW w k) x = Int.ofNat (cntW w x k)
  | 0 => rfl
  | k + 1 => by
    show ev k (add k (litW w k) (constP (Int.ofNat (w k)) k)) x + ind (x k) * ev k (constP (0 - Int.ofNat (w k)) k) x =
      Int.ofNat (cntW w x k + (match x k with | true => 0 | false => w k))
    rw [ev_add, ev_litW w x k, ev_constP, ev_constP]
    match x k with
    | true =>
      show Int.ofNat (cntW w x k) + Int.ofNat (w k) + 1 * (0 - Int.ofNat (w k)) = Int.ofNat (cntW w x k) + Int.ofNat 0
      generalize Int.ofNat (cntW w x k) = a
      generalize Int.ofNat (w k) = c
      have e0 : Int.ofNat 0 = 0 := rfl
      rw [e0]
      lib_int
    | false =>
      show Int.ofNat (cntW w x k) + Int.ofNat (w k) + 0 * (0 - Int.ofNat (w k)) = Int.ofNat (cntW w x k) + Int.ofNat (w k)
      generalize Int.ofNat (cntW w x k) = a
      generalize Int.ofNat (w k) = c
      lib_int

theorem deg_litW (w : Nat → Nat) : ∀ k, Deg k 1 (litW w k)
  | 0 => trivial
  | k + 1 => ⟨deg_add k 1 _ _ (deg_litW w k) (deg_mono k 0 1 _ (deg_constP _ k) (Nat.zero_le 1)), deg_constP _ k⟩

theorem deg_prodG {N : Nat} (G : Nat → MP N) (d : Nat) (hG : ∀ j, Deg N d (G j)) : ∀ k, Deg N (d * k) (prodG G k)
  | 0 => deg_mono N 0 _ _ (deg_constP 1 N) (Nat.zero_le _)
  | k + 1 => by
    have e : d * (k + 1) = d + d * k := by
      show d * k + d = d + d * k
      exact Nat.add_comm _ _
    rw [e]
    exact deg_mul N d (d * k) _ _ (hG k) (deg_prodG G d hG k)

theorem prodL (q : Int) (gval : Int → Int)
    (fac : ∀ s, (Dv q s ∧ Dv q (gval s - 1)) ∨ (¬ Dv q s ∧ Dv q (gval s)))
    (N : Nat) (w : Nat → Nat → Nat) (G : Nat → MP N)
    (hG : ∀ j x, ev N (G j) x = gval (Int.ofNat (cntW (w j) x N))) (x : Nat → Bool) : ∀ k,
    (Dv q (ev N (prodG G k) x - 1) ∧ ∀ j, j < k → Dv q (Int.ofNat (cntW (w j) x N))) ∨
    (Dv q (ev N (prodG G k) x) ∧ ∃ j, j < k ∧ ¬ Dv q (Int.ofNat (cntW (w j) x N)))
  | 0 => Or.inl ⟨⟨0, by
      show ev N (constP 1 N) x - 1 = q * 0
      rw [ev_constP]
      lib_int⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | k + 1 => by
    have em : ev N (prodG G (k + 1)) x = ev N (G k) x * ev N (prodG G k) x := ev_mul x N _ _
    rw [em, hG k x]
    match fac (Int.ofNat (cntW (w k) x N)), prodL q gval fac N w G hG x k with
    | Or.inl ⟨hs, ⟨a, ha⟩⟩, Or.inl ⟨⟨b, hb⟩, hl⟩ =>
      exact Or.inl ⟨⟨q * a * b + a + b, by
          have e1 : gval (Int.ofNat (cntW (w k) x N)) = q * a + 1 := by
            have : gval (Int.ofNat (cntW (w k) x N)) = (gval (Int.ofNat (cntW (w k) x N)) - 1) + 1 := by lib_int
            rw [this, ha]
          have e2 : ev N (prodG G k) x = q * b + 1 := by
            have : ev N (prodG G k) x = (ev N (prodG G k) x - 1) + 1 := by lib_int
            rw [this, hb]
          rw [e1, e2]; lib_int⟩,
        fun j hj => match Nat.lt_or_ge j k with
          | Or.inl hlt => hl j hlt
          | Or.inr hg => by
            have ej : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
            rw [ej]
            exact hs⟩
    | Or.inl ⟨_, ⟨a, ha⟩⟩, Or.inr ⟨⟨b, hb⟩, ⟨j, hj, hn⟩⟩ =>
      exact Or.inr ⟨⟨(q * a + 1) * b, by
          have e1 : gval (Int.ofNat (cntW (w k) x N)) = q * a + 1 := by
            have : gval (Int.ofNat (cntW (w k) x N)) = (gval (Int.ofNat (cntW (w k) x N)) - 1) + 1 := by lib_int
            rw [this, ha]
          rw [e1, hb]; lib_int⟩, ⟨j, Nat.lt_succ_of_lt hj, hn⟩⟩
    | Or.inr ⟨hn, ⟨a, ha⟩⟩, _ =>
      exact Or.inr ⟨⟨a * ev N (prodG G k) x, by rw [ha]; lib_int⟩, ⟨k, Nat.lt_succ_self k, hn⟩⟩

theorem dv_of_md (m c : Nat) (h : md (m + 1) c = 0) : Dv (Int.ofNat (m + 1)) (Int.ofNat c) := by
  have s := spec (m + 1) c
  generalize dv (m + 1) c = D at s
  rw [h] at s
  refine ⟨Int.ofNat D, ?_⟩
  rw [s]
  rfl

theorem md_of_dv (m c : Nat) (h : Dv (Int.ofNat (m + 1)) (Int.ofNat c)) : md (m + 1) c = 0 :=
  match h with
  | ⟨.ofNat u, hu⟩ => md_zero_of_dvd (Nat.succ_pos m) ⟨u, Int.ofNat.inj (hu : Int.ofNat c = Int.ofNat ((m + 1) * u))⟩
  | ⟨.negSucc u, hu⟩ => Int.noConfusion (hu : Int.ofNat c = Int.negSucc ((m + 1) * u + m))

theorem allZ_true (m : Nat) (w : Nat → Nat → Nat) (x : Nat → Bool) (N : Nat) : ∀ k, allZ m w x N k = true →
    ∀ j, j < k → md (m + 1) (cntW (w j) x N) = 0
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h' : (Nat.beq (md (m + 1) (cntW (w k) x N)) 0 && allZ m w x N k) = true := h
    match hb : Nat.beq (md (m + 1) (cntW (w k) x N)) 0, ha : allZ m w x N k with
    | true, true =>
      match Nat.lt_or_ge j k with
      | Or.inl hl => exact allZ_true m w x N k ha j hl
      | Or.inr hg =>
        have ej : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
        rw [ej]
        exact beq_true hb
    | false, true =>
      rw [hb] at h'
      exact Bool.noConfusion h'
    | false, false =>
      rw [hb] at h'
      exact Bool.noConfusion h'
    | true, false =>
      rw [hb, ha] at h'
      exact Bool.noConfusion h'

theorem allZ_of (m : Nat) (w : Nat → Nat → Nat) (x : Nat → Bool) (N : Nat) : ∀ k,
    (∀ j, j < k → md (m + 1) (cntW (w j) x N) = 0) → allZ m w x N k = true
  | 0, _ => rfl
  | k + 1, h => by
    show (Nat.beq (md (m + 1) (cntW (w k) x N)) 0 && allZ m w x N k) = true
    rw [h k (Nat.lt_succ_self k), allZ_of m w x N k (fun j hj => h j (Nat.lt_succ_of_lt hj)), LibAccModFlip.beq_self]
    rfl

theorem cntW_loc (w : Nat → Nat) (x y : Nat → Bool) : ∀ N, (∀ i, i < N → x i = y i) → cntW w x N = cntW w y N
  | 0, _ => rfl
  | N + 1, h => by
    show cntW w x N + (match x N with | true => 0 | false => w N) = cntW w y N + (match y N with | true => 0 | false => w N)
    rw [cntW_loc w x y N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem andN_loc (x y : Nat → Bool) : ∀ N, (∀ i, i < N → x i = y i) → andN x N = andN y N
  | 0, _ => rfl
  | N + 1, h => by
    show (x N && andN x N) = (y N && andN y N)
    rw [andN_loc x y N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem allZ_loc (m : Nat) (w : Nat → Nat → Nat) (x y : Nat → Bool) (N : Nat) (h : ∀ i, i < N → x i = y i) :
    ∀ k, allZ m w x N k = allZ m w y N k
  | 0 => rfl
  | k + 1 => by
    show (Nat.beq (md (m + 1) (cntW (w k) x N)) 0 && allZ m w x N k) =
      (Nat.beq (md (m + 1) (cntW (w k) y N)) 0 && allZ m w y N k)
    rw [cntW_loc (w k) x y N h, allZ_loc m w x y N h k]

theorem andN_false (x : Nat → Bool) : ∀ N, andN x N = false → ∃ b, b < N ∧ x b = false
  | 0, h => Bool.noConfusion h
  | N + 1, h => by
    have h' : (x N && andN x N) = false := h
    match hx : x N with
    | false => exact ⟨N, Nat.lt_succ_self N, hx⟩
    | true =>
      rw [hx] at h'
      match andN_false x N h' with
      | ⟨b, hb, he⟩ => exact ⟨b, Nat.lt_succ_of_lt hb, he⟩

theorem cntW_zero (w : Nat → Nat) (x : Nat → Bool) : ∀ N, (∀ i, i < N → x i = true) → cntW w x N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show cntW w x N + (match x N with | true => 0 | false => w N) = 0
    rw [cntW_zero w x N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]
    rfl

/-- **Zero-sum subset from a degree bound.** -/
theorem zs (m : Nat) (gval : Int → Int)
    (fac : ∀ s, (Dv (Int.ofNat (m + 1)) s ∧ Dv (Int.ofNat (m + 1)) (gval s - 1)) ∨
      (¬ Dv (Int.ofNat (m + 1)) s ∧ Dv (Int.ofNat (m + 1)) (gval s)))
    (hq : ¬ Dv (Int.ofNat (m + 1)) (0 - 1))
    (N : Nat) (w : Nat → Nat → Nat) (G : Nat → MP N)
    (hG : ∀ j x, ev N (G j) x = gval (Int.ofNat (cntW (w j) x N)))
    (d : Nat) (hd : ∀ j, Deg N d (G j)) (k : Nat) (hN : d * k < N) :
    ∃ x : Nat → Bool, (∃ b, b < N ∧ x b = false) ∧ ∀ j, j < k → md (m + 1) (cntW (w j) x N) = 0 := by
  let Q : (Nat → Bool) → Bool := fun x => andN x N || !(allZ m w x N k)
  have hL : Loc N Q := fun x y hxy => by
    show (andN x N || !(allZ m w x N k)) = (andN y N || !(allZ m w y N k))
    rw [andN_loc x y N hxy, allZ_loc m w x y N hxy k]
  match search N Q hL with
  | Or.inl hall =>
    have hh : ∀ x, Dv (Int.ofNat (m + 1)) (ev N (prodG G k) x - ind (andN x N)) := fun x => by
      match hA : andN x N, prodL (Int.ofNat (m + 1)) gval fac N w G hG x k with
      | true, Or.inl ⟨hp, _⟩ => exact hp
      | true, Or.inr ⟨_, ⟨j, _, hn⟩⟩ =>
        have hc := cntW_zero (w j) x N (LibAccDavBound.andN_at x N hA)
        rw [hc] at hn
        exact absurd ⟨0, rfl⟩ hn
      | false, Or.inl ⟨_, hl⟩ =>
        have hz := allZ_of m w x N k (fun j hj => md_of_dv m _ (hl j hj))
        have hq' : Q x = true := hall x
        have hq2 : (andN x N || !(allZ m w x N k)) = true := hq'
        rw [hA, hz] at hq2
        exact Bool.noConfusion hq2
      | false, Or.inr ⟨⟨a, hp⟩, _⟩ =>
        exact ⟨a, by
          show ev N (prodG G k) x - 0 = Int.ofNat (m + 1) * a
          rw [hp]
          lib_int⟩
    exact absurd (and_deg (Int.ofNat (m + 1)) hq N (d * k) (prodG G k) hh (deg_prodG G d hd k))
      (Nat.not_le_of_gt hN)
  | Or.inr ⟨x, hx⟩ =>
    have hx2 : (andN x N || !(allZ m w x N k)) = false := hx
    match hA : andN x N, hZ : allZ m w x N k with
    | false, true => exact ⟨x, andN_false x N hA, allZ_true m w x N k hZ⟩
    | true, _ =>
      rw [hA] at hx2
      exact Bool.noConfusion hx2
    | false, false =>
      rw [hA, hZ] at hx2
      exact Bool.noConfusion hx2

theorem duoN : ∀ n : Nat, ∃ t : Nat, n = 2 * t ∨ n = 2 * t + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => match duoN n with
    | ⟨t, Or.inl h⟩ => ⟨t, Or.inr (by rw [h])⟩
    | ⟨t, Or.inr h⟩ => ⟨t + 1, Or.inl (by rw [h]; generalize t = u; lib_nat)⟩

theorem duo : ∀ s : Int, ∃ t : Int, s = 2 * t ∨ s = 2 * t + 1
  | .ofNat n => match duoN n with
    | ⟨t, Or.inl h⟩ => ⟨.ofNat t, Or.inl (by rw [h]; rfl)⟩
    | ⟨t, Or.inr h⟩ => ⟨.ofNat t, Or.inr (by rw [h]; rfl)⟩
  | .negSucc n => match duoN n with
    | ⟨t, Or.inl h⟩ => ⟨0 - Int.ofNat t - 1, Or.inr (by
        have e : Int.negSucc n = 0 - Int.ofNat (n + 1) := rfl
        rw [e, h]
        have e3 : Int.ofNat (2 * t + 1) = 2 * Int.ofNat t + 1 := rfl
        rw [e3]
        generalize Int.ofNat t = u
        lib_int)⟩
    | ⟨t, Or.inr h⟩ => ⟨0 - Int.ofNat t - 1, Or.inl (by
        have e : Int.negSucc n = 0 - Int.ofNat (n + 1) := rfl
        rw [e, h]
        have e3 : Int.ofNat (2 * t + 1 + 1) = 2 * Int.ofNat t + 2 := rfl
        rw [e3]
        generalize Int.ofNat t = u
        lib_int)⟩

theorem not_dv2 : ¬ Dv 2 (0 - 1) := fun ⟨t, ht⟩ =>
  match t, ht with
  | .ofNat _, h => Int.noConfusion h
  | .negSucc _, h => Nat.noConfusion (Int.negSucc.inj h)

theorem fac2 (s : Int) : (Dv 2 s ∧ Dv 2 (1 - s - 1)) ∨ (¬ Dv 2 s ∧ Dv 2 (1 - s)) :=
  match duo s with
  | ⟨t, Or.inl e⟩ => Or.inl ⟨⟨t, e⟩, ⟨0 - t, by rw [e]; lib_int⟩⟩
  | ⟨t, Or.inr e⟩ => Or.inr ⟨fun ⟨u, hu⟩ => not_dv2 ⟨t - u, by
      have : (0 : Int) - 1 = 2 * t - s := by rw [e]; lib_int
      rw [this, hu]; lib_int⟩, ⟨0 - t, by rw [e]; lib_int⟩⟩

/-- **q = 3:** more than 2k items give a nonempty chosen set with all k weighted counts divisible by 3. -/
theorem zs3 (N : Nat) (w : Nat → Nat → Nat) (k : Nat) (hN : 2 * k < N) :
    ∃ x : Nat → Bool, (∃ b, b < N ∧ x b = false) ∧ ∀ j, j < k → md 3 (cntW (w j) x N) = 0 :=
  zs 2 (fun s => 1 - s * s) fac3 not_dv3 N w (fun j => sub N (constP 1 N) (mul N (litW (w j) N) (litW (w j) N)))
    (fun j x => by
      show ev N (sub N (constP 1 N) (mul N (litW (w j) N) (litW (w j) N))) x = _
      rw [ev_sub, ev_mul, ev_constP, ev_litW])
    2 (fun j => deg_sub N 2 _ _ (deg_mono N 0 2 _ (deg_constP 1 N) (Nat.zero_le 2))
      (deg_mul N 1 1 _ _ (deg_litW (w j) N) (deg_litW (w j) N))) k hN

/-- **q = 2:** more than k items give a nonempty chosen set with all k weighted counts even. -/
theorem zs2 (N : Nat) (w : Nat → Nat → Nat) (k : Nat) (hN : 1 * k < N) :
    ∃ x : Nat → Bool, (∃ b, b < N ∧ x b = false) ∧ ∀ j, j < k → md 2 (cntW (w j) x N) = 0 :=
  zs 1 (fun s => 1 - s) fac2 not_dv2 N w (fun j => sub N (constP 1 N) (litW (w j) N))
    (fun j x => by
      show ev N (sub N (constP 1 N) (litW (w j) N)) x = _
      rw [ev_sub, ev_constP, ev_litW])
    1 (fun j => deg_sub N 1 _ _ (deg_mono N 0 1 _ (deg_constP 1 N) (Nat.zero_le 1)) (deg_litW (w j) N)) k hN

end LibAccZeroSum

#print axioms LibAccZeroSum.ev_litW
#print axioms LibAccZeroSum.deg_litW
#print axioms LibAccZeroSum.deg_prodG
#print axioms LibAccZeroSum.prodL
#print axioms LibAccZeroSum.dv_of_md
#print axioms LibAccZeroSum.md_of_dv
#print axioms LibAccZeroSum.allZ_true
#print axioms LibAccZeroSum.allZ_of
#print axioms LibAccZeroSum.cntW_loc
#print axioms LibAccZeroSum.andN_loc
#print axioms LibAccZeroSum.allZ_loc
#print axioms LibAccZeroSum.andN_false
#print axioms LibAccZeroSum.cntW_zero
#print axioms LibAccZeroSum.zs
#print axioms LibAccZeroSum.duoN
#print axioms LibAccZeroSum.duo
#print axioms LibAccZeroSum.not_dv2
#print axioms LibAccZeroSum.fac2
#print axioms LibAccZeroSum.zs3
#print axioms LibAccZeroSum.zs2
