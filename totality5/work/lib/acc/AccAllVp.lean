/-
  lib/acc/AccAllVp.lean — T46 shared library, P vs NP cell 5' (round 259, route (ii) for a general prime p: Smolensky
  counting modulo p): the list allVp P m of all vectors in {0, …, P−1}^m, the P-analogue of AccSurjCount.allV. It has
  length P^m (len_allVp), no duplicates (nd_allVp), contains exactly the length-m vectors with entries below P
  (allVp_mem, allVp_lt, allVp_len), and P^a ≤ P^b forces a ≤ b for P ≥ 2 (powP_le).
    pre, len_pre, mem_pre, nd_pre, mem_appL, mem_appR, mem_mapC, mem_pre_of, allVp, len_allVp, nd_allVp, allVp_mem, allVp_lt, allVp_len, powP_pos, powP_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSurjCount

namespace LibAccAllVp
open LibAccSurjCount

/-- the blocks c' :: A for c' < c. -/
def pre : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | c + 1, A => A.map (fun v => c :: v) ++ pre c A

theorem len_pre (A : List (List Nat)) : ∀ c, (pre c A).length = c * A.length
  | 0 => (Nat.zero_mul _).symm
  | c + 1 => by
    show (A.map (fun v => c :: v) ++ pre c A).length = (c + 1) * A.length
    rw [lenA, len_map', len_pre A c]
    generalize A.length = n; lib_nat

theorem mem_pre (A : List (List Nat)) : ∀ c u, u ∈ pre c A → ∃ c' v, c' < c ∧ v ∈ A ∧ u = c' :: v
  | 0, _, h => nomatch h
  | c + 1, u, h => match memA_or _ _ u h with
    | Or.inl h1 => match mem_cons_map c A u h1 with
      | ⟨v, hv, e⟩ => ⟨c, v, Nat.lt_succ_self c, hv, e⟩
    | Or.inr h2 => match mem_pre A c u h2 with
      | ⟨c', v, hc, hv, e⟩ => ⟨c', v, Nat.lt_succ_of_lt hc, hv, e⟩

theorem nd_pre (A : List (List Nat)) (hA : Nd A) : ∀ c, Nd (pre c A)
  | 0 => trivial
  | c + 1 => nd_app _ _ (nd_map c A hA) (nd_pre A hA c) (fun u h1 h2 => by
      obtain ⟨v1, _, e1⟩ := mem_cons_map c A u h1
      obtain ⟨c', v2, hc, _, e2⟩ := mem_pre A c u h2
      have := (cons_inj' (e1.symm.trans e2)).1
      rw [this] at hc
      exact Nat.lt_irrefl _ hc)

/-- all vectors in {0, …, P−1}^m. -/
def allVp (P : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => pre P (allVp P m)

theorem len_allVp (P : Nat) : ∀ m, (allVp P m).length = P ^ m
  | 0 => rfl
  | m + 1 => by
    show (pre P (allVp P m)).length = P ^ m * P
    rw [len_pre, len_allVp P m, Nat.mul_comm]

theorem nd_allVp (P : Nat) : ∀ m, Nd (allVp P m)
  | 0 => ⟨(fun h => nomatch h), trivial⟩
  | m + 1 => nd_pre _ (nd_allVp P m) P

theorem mem_appL (x : List Nat) : ∀ (L1 L2 : List (List Nat)), x ∈ L1 → x ∈ L1 ++ L2
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: L1, L2, List.Mem.tail _ h => List.Mem.tail _ (mem_appL x L1 L2 h)

theorem mem_appR (x : List Nat) : ∀ (L1 L2 : List (List Nat)), x ∈ L2 → x ∈ L1 ++ L2
  | [], _, h => h
  | _ :: L1, L2, h => List.Mem.tail _ (mem_appR x L1 L2 h)

theorem mem_mapC (c : Nat) (v : List Nat) : ∀ A : List (List Nat), v ∈ A → (c :: v) ∈ A.map (fun w => c :: w)
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: A, List.Mem.tail _ h => List.Mem.tail _ (mem_mapC c v A h)

theorem mem_pre_of (A : List (List Nat)) (v : List Nat) (hv : v ∈ A) : ∀ c a, a < c → (a :: v) ∈ pre c A
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, a, h => by
    show (a :: v) ∈ A.map (fun v => c :: v) ++ pre c A
    match Nat.decEq a c with
    | isTrue e =>
      rw [e]
      exact mem_appL _ _ _ (mem_mapC c v A hv)
    | isFalse ne =>
      exact mem_appR _ _ _ (mem_pre_of A v hv c a (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))

theorem allVp_mem (P : Nat) : ∀ (v : List Nat), (∀ a, a ∈ v → a < P) → v ∈ allVp P v.length
  | [], _ => List.Mem.head _
  | a :: v, h => mem_pre_of _ v (allVp_mem P v (fun b hb => h b (List.Mem.tail _ hb))) P a (h a (List.Mem.head _))

theorem allVp_lt (P : Nat) : ∀ m (v : List Nat), v ∈ allVp P m → ∀ a, a ∈ v → a < P
  | 0, _, List.Mem.head _, _, ha => nomatch ha
  | m + 1, u, hu, a, ha => by
    obtain ⟨c', v, hc, hv, e⟩ := mem_pre _ P u hu
    rw [e] at ha
    match ha with
    | List.Mem.head _ => exact hc
    | List.Mem.tail _ h => exact allVp_lt P m v hv a h

theorem allVp_len (P : Nat) : ∀ m (v : List Nat), v ∈ allVp P m → v.length = m
  | 0, _, List.Mem.head _ => rfl
  | m + 1, u, hu => by
    obtain ⟨c', v, _, hv, e⟩ := mem_pre _ P u hu
    rw [e]; exact congrArg (· + 1) (allVp_len P m v hv)

theorem powP_pos (P : Nat) (hP : 1 ≤ P) : ∀ a : Nat, 1 ≤ P ^ a
  | 0 => Nat.le_refl 1
  | a + 1 => Nat.le_trans (powP_pos P hP a) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hP))

theorem powP_le (P : Nat) (hP : 2 ≤ P) : ∀ a b : Nat, P ^ a ≤ P ^ b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => absurd h (Nat.not_le_of_gt (by
      show 1 < P ^ a * P
      have : 1 ≤ P ^ a := powP_pos P (Nat.le_trans (by decide) hP) a
      exact Nat.lt_of_lt_of_le hP (Nat.le_trans (Nat.le_of_eq (Nat.one_mul P).symm) (Nat.mul_le_mul_right P this))))
  | a + 1, b + 1, h => Nat.succ_le_succ (powP_le P hP a b (Nat.le_of_mul_le_mul_right h (Nat.lt_of_lt_of_le (by decide) hP)))

end LibAccAllVp

#print axioms LibAccAllVp.len_pre
#print axioms LibAccAllVp.mem_pre
#print axioms LibAccAllVp.nd_pre
#print axioms LibAccAllVp.len_allVp
#print axioms LibAccAllVp.nd_allVp
#print axioms LibAccAllVp.mem_appL
#print axioms LibAccAllVp.mem_appR
#print axioms LibAccAllVp.mem_mapC
#print axioms LibAccAllVp.mem_pre_of
#print axioms LibAccAllVp.allVp_mem
#print axioms LibAccAllVp.allVp_lt
#print axioms LibAccAllVp.allVp_len
#print axioms LibAccAllVp.powP_pos
#print axioms LibAccAllVp.powP_le
