/-
  lib/acc/AccNechCount.lean — T46 shared library, P vs NP cell 5' (combination C2 of work/PNP_MAG.md): the
  Nechiporuk count for ACC0 formulas. If an ACC0 formula g computes F and depends on a block, then any list of
  outside assignments whose subfunctions of F on the block are pairwise different has length at most
  4·(ndA g + 5)^(3·(block leaves of g)). The descriptions D z g (AccNechAF) have one length for all z (lenD), entries
  at most ndA g + 3 (entD), so a base-(ndA g + 5) code is injective on them; pigeonhole (AccCertPos.pigeon) ends it.
    ndA, AllLe, entD        node count; entries of descriptions are at most ndA g + 3
    code, fullC, dm_uniq    base-B codes and their injectivity (code_inj, full_inj) and size (code_lt, full_lt)
    nech_count              the count above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechSep
import lib.acc.AccCertPos

namespace LibAccNechCount
open Found.Pnp815 LibAccNechAF LibAccNechSep LibAccPrimeList LibAccCertPos

mutual
def ndA : AF → Nat
  | .var _ => 1
  | .neg f => ndA f + 1
  | .andG l => ndL l + 1
  | .orG l => ndL l + 1
  | .modG _ l => ndL l + 1
def ndL : AFL → Nat
  | .nil => 0
  | .cons f l => ndA f + ndL l
end

theorem one_le_ndA : ∀ f : AF, 1 ≤ ndA f
  | .var _ => Nat.le_refl 1
  | .neg _ => Nat.succ_le_succ (Nat.zero_le _)
  | .andG _ => Nat.succ_le_succ (Nat.zero_le _)
  | .orG _ => Nat.succ_le_succ (Nat.zero_le _)
  | .modG _ _ => Nat.succ_le_succ (Nat.zero_le _)

def AllLe (K : Nat) : List Nat → Prop
  | [] => True
  | a :: l => a ≤ K ∧ AllLe K l

theorem allLe_mono (K K' : Nat) (h : K ≤ K') : ∀ l, AllLe K l → AllLe K' l
  | [], _ => trivial
  | _ :: l, ⟨h1, h2⟩ => ⟨Nat.le_trans h1 h, allLe_mono K K' h l h2⟩

theorem allLe_app (K : Nat) : ∀ l m, AllLe K l → AllLe K m → AllLe K (l ++ m)
  | [], _, _, hm => hm
  | _ :: l, m, ⟨h1, h2⟩, hm => ⟨h1, allLe_app K l m h2 hm⟩

theorem fcnt_le (inB : Nat → Bool) (z : Nat → Bool) : ∀ l : AFL, fCnt inB z l ≤ ndL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show cond (dA inB f) (fCnt inB z l) (fCnt inB z l + cond (evA z f) 1 0) ≤ ndA f + ndL l
    have ih := fcnt_le inB z l
    cases dA inB f with
    | true => exact Nat.le_trans ih (Nat.le_add_left _ _)
    | false =>
      have hc : cond (evA z f) 1 0 ≤ 1 := by cases evA z f <;> decide
      exact Nat.le_trans (Nat.add_le_add ih (Nat.le_trans hc (one_le_ndA f)))
        (Nat.le_of_eq (by generalize ndL l = a; generalize ndA f = b; lib_nat))

theorem enc_le (c : Bool × Bool) : enc c ≤ 3 := by
  cases c with
  | mk a b => cases a <;> cases b <;> decide

theorem c10_le (b : Bool) (K : Nat) : cond b 1 0 ≤ K + 1 := by
  cases b
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (Nat.zero_le _)

theorem le3 (a K : Nat) (h : a ≤ 3) : a ≤ K + 3 := Nat.le_trans h (Nat.le_add_left 3 K)

mutual
theorem entD (inB : Nat → Bool) (z : Nat → Bool) : ∀ g : AF, AllLe (ndA g + 3) (D inB z g).2
  | .var _ => trivial
  | .neg f => allLe_mono _ _ (Nat.add_le_add_right (Nat.le_succ _) 3) _ (entD inB z f)
  | .andG l => by
    show AllLe (ndL l + 1 + 3) (cond (Nat.beq (nD inB l) 1)
      (((fAll inB z l && (DL1 inB z l).1.1), (fAll inB z l && (DL1 inB z l).1.2)), (DL1 inB z l).2)
      ((true, false), cond (fAll inB z l) 1 0 :: DLc inB z l)).2
    have ih := entDL inB z l
    have hm : ndL l + 3 ≤ ndL l + 1 + 3 := Nat.add_le_add_right (Nat.le_succ _) 3
    cases Nat.beq (nD inB l) 1 with
    | true => exact allLe_mono _ _ hm _ ih.1
    | false => exact ⟨Nat.le_trans (c10_le _ 0) (Nat.le_add_left _ _), allLe_mono _ _ hm _ ih.2⟩
  | .orG l => by
    show AllLe (ndL l + 1 + 3) (cond (Nat.beq (nD inB l) 1)
      (((fAny inB z l || (DL1 inB z l).1.1), (fAny inB z l || (DL1 inB z l).1.2)), (DL1 inB z l).2)
      ((true, false), cond (fAny inB z l) 1 0 :: DLc inB z l)).2
    have ih := entDL inB z l
    have hm : ndL l + 3 ≤ ndL l + 1 + 3 := Nat.add_le_add_right (Nat.le_succ _) 3
    cases Nat.beq (nD inB l) 1 with
    | true => exact allLe_mono _ _ hm _ ih.1
    | false => exact ⟨Nat.le_trans (c10_le _ 0) (Nat.le_add_left _ _), allLe_mono _ _ hm _ ih.2⟩
  | .modG m l => by
    show AllLe (ndL l + 1 + 3) (cond (Nat.beq (nD inB l) 1)
      ((mvB m (fCnt inB z l + cond (DL1 inB z l).1.1 1 0), mvB m (fCnt inB z l + cond (DL1 inB z l).1.2 1 0)), (DL1 inB z l).2)
      ((true, false), fCnt inB z l :: DLc inB z l)).2
    have ih := entDL inB z l
    have hm : ndL l + 3 ≤ ndL l + 1 + 3 := Nat.add_le_add_right (Nat.le_succ _) 3
    cases Nat.beq (nD inB l) 1 with
    | true => exact allLe_mono _ _ hm _ ih.1
    | false => exact ⟨Nat.le_trans (fcnt_le inB z l) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ 3)),
                      allLe_mono _ _ hm _ ih.2⟩
theorem entDL (inB : Nat → Bool) (z : Nat → Bool) : ∀ l : AFL,
    AllLe (ndL l + 3) (DL1 inB z l).2 ∧ AllLe (ndL l + 3) (DLc inB z l)
  | .nil => ⟨trivial, trivial⟩
  | .cons f l => by
    have ih := entDL inB z l
    have hf := entD inB z f
    have m1 : ndA f + 3 ≤ ndA f + ndL l + 3 := Nat.add_le_add_right (Nat.le_add_right _ _) 3
    have m2 : ndL l + 3 ≤ ndA f + ndL l + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) 3
    show AllLe (ndA f + ndL l + 3) (cond (dA inB f) (D inB z f) (DL1 inB z l)).2 ∧
      AllLe (ndA f + ndL l + 3) (cond (dA inB f) (enc (D inB z f).1 :: ((D inB z f).2 ++ DLc inB z l)) (DLc inB z l))
    cases dA inB f with
    | true => exact ⟨allLe_mono _ _ m1 _ hf, ⟨le3 _ _ (enc_le _), allLe_app _ _ _ (allLe_mono _ _ m1 _ hf) (allLe_mono _ _ m2 _ ih.2)⟩⟩
    | false => exact ⟨allLe_mono _ _ m2 _ ih.1, allLe_mono _ _ m2 _ ih.2⟩
end

theorem add_cancel_r (a b : Nat) : ∀ m, a + m = b + m → a = b
  | 0, h => h
  | m + 1, h => add_cancel_r a b m (Nat.succ.inj h)

theorem dm_uniq (m : Nat) : ∀ q q' r r', r < m → r' < m → r + m * q = r' + m * q' → r = r' ∧ q = q'
  | 0, 0, _, _, _, _, h => ⟨h, rfl⟩
  | 0, q' + 1, r, r', hr, _, h => by
    have h2 : m ≤ r' + (m * q' + m) := Nat.le_trans (Nat.le_add_left m (m * q')) (Nat.le_add_left _ r')
    have h3 : r = r' + (m * q' + m) := h
    rw [← h3] at h2
    exact absurd (Nat.lt_of_lt_of_le hr h2) (Nat.lt_irrefl r)
  | q + 1, 0, r, r', _, hr', h => by
    have h2 : m ≤ r + (m * q + m) := Nat.le_trans (Nat.le_add_left m (m * q)) (Nat.le_add_left _ r)
    have h3 : r + (m * q + m) = r' := h
    rw [h3] at h2
    exact absurd (Nat.lt_of_lt_of_le hr' h2) (Nat.lt_irrefl r')
  | q + 1, q' + 1, r, r', hr, hr', h => by
    have h2 : r + m * q + m = r' + m * q' + m := by
      have h3 : r + (m * q + m) = r' + (m * q' + m) := h
      rw [Nat.add_assoc, Nat.add_assoc]; exact h3
    have ih := dm_uniq m q q' r r' hr hr' (add_cancel_r _ _ m h2)
    exact ⟨ih.1, congrArg Nat.succ ih.2⟩

def code (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + 1 + B * code B l

theorem code_inj (K : Nat) : ∀ l1 l2 : List Nat, l1.length = l2.length → AllLe K l1 → AllLe K l2 →
    code (K + 2) l1 = code (K + 2) l2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _, _, _ => Nat.noConfusion hl
  | a :: l1, b :: l2, hl, ⟨ha, h1⟩, ⟨hb, h2⟩, h => by
    have hu := dm_uniq (K + 2) (code (K + 2) l1) (code (K + 2) l2) (a + 1) (b + 1)
      (Nat.succ_le_succ (Nat.succ_le_succ ha)) (Nat.succ_le_succ (Nat.succ_le_succ hb)) h
    rw [Nat.succ.inj hu.1, code_inj K l1 l2 (Nat.succ.inj hl) h1 h2 hu.2]

theorem code_lt (K : Nat) : ∀ l : List Nat, AllLe K l → code (K + 2) l + 1 ≤ (K + 2) ^ l.length
  | [], _ => Nat.le_refl 1
  | a :: l, ⟨ha, hl⟩ => by
    have ih := code_lt K l hl
    show a + 1 + (K + 2) * code (K + 2) l + 1 ≤ (K + 2) ^ l.length * (K + 2)
    have e1 : a + 1 + (K + 2) * code (K + 2) l + 1 = (a + 2) + (K + 2) * code (K + 2) l := by
      generalize (K + 2) * code (K + 2) l = c; lib_nat
    have e2 : (K + 2) + (K + 2) * code (K + 2) l = (K + 2) * (code (K + 2) l + 1) := by
      generalize code (K + 2) l = c; generalize K + 2 = B; lib_nat
    rw [e1, Nat.mul_comm ((K + 2) ^ l.length)]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ (Nat.succ_le_succ ha)) _)
      (Nat.le_trans (Nat.le_of_eq e2) (Nat.mul_le_mul_left _ ih))

def fullC (K : Nat) (d : (Bool × Bool) × List Nat) : Nat := enc d.1 + 4 * code (K + 2) d.2

theorem full_inj (K : Nat) (d1 d2 : (Bool × Bool) × List Nat) (hl : d1.2.length = d2.2.length)
    (h1 : AllLe K d1.2) (h2 : AllLe K d2.2) (h : fullC K d1 = fullC K d2) : d1 = d2 := by
  have hu := dm_uniq 4 _ _ _ _ (Nat.lt_succ_of_le (enc_le d1.1)) (Nat.lt_succ_of_le (enc_le d2.1)) h
  have e1 := enc_inj _ _ hu.1
  have e2 := code_inj K _ _ hl h1 h2 hu.2
  cases d1 with
  | mk a b => cases d2 with
    | mk c d => show (a, b) = (c, d); rw [show a = c from e1, show b = d from e2]

theorem full_lt (K : Nat) (d : (Bool × Bool) × List Nat) (h : AllLe K d.2) :
    fullC K d + 1 ≤ 4 * (K + 2) ^ d.2.length := by
  have hc := code_lt K d.2 h
  show enc d.1 + 4 * code (K + 2) d.2 + 1 ≤ 4 * (K + 2) ^ d.2.length
  have e : enc d.1 + 4 * code (K + 2) d.2 + 1 = (enc d.1 + 1) + 4 * code (K + 2) d.2 := by
    generalize 4 * code (K + 2) d.2 = c; generalize enc d.1 = a; lib_nat
  have e2 : 4 + 4 * code (K + 2) d.2 = 4 * (code (K + 2) d.2 + 1) := by
    generalize code (K + 2) d.2 = c; lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ (enc_le d.1)) _)
    (Nat.le_trans (Nat.le_of_eq e2) (Nat.mul_le_mul_left 4 hc))

theorem pow_mono (B : Nat) (a : Nat) : ∀ k, (B + 1) ^ a ≤ (B + 1) ^ (a + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    show (B + 1) ^ a ≤ (B + 1) ^ (a + k) * (B + 1)
    exact Nat.le_trans (pow_mono B a k) (Nat.le_add_left _ ((B + 1) ^ (a + k) * B))

theorem beqr : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqr n

def rng : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rng n

theorem len_rng : ∀ n, (rng n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rng n)

theorem mem_rng (x : Nat) : ∀ n, x < n → memB x (rng n) = true
  | 0, h => absurd h (Nat.not_lt_zero x)
  | n + 1, h => by
    show (Nat.beq x n || memB x (rng n)) = true
    cases hb : Nat.beq x n with
    | true => rfl
    | false =>
      match Nat.le.dest (Nat.le_of_lt_succ h) with
      | ⟨0, e⟩ => rw [show x = n from e, beqr n] at hb; exact Bool.noConfusion hb
      | ⟨k + 1, e⟩ => exact mem_rng x n (Nat.le.intro (show x + 1 + k = n by rw [← e]; generalize x = a; lib_nat))

theorem len_map {A B : Type} (f : A → B) : ∀ l : List A, (LibAccMcsp.mapB f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem sub_map {A : Type} (f : A → Nat) (N : Nat) (h : ∀ a, f a < N) : ∀ l : List A, SubB (rng N) (LibAccMcsp.mapB f l)
  | [] => trivial
  | a :: l => ⟨mem_rng _ N (h a), sub_map f N h l⟩

theorem memB_false (a : Nat) : ∀ l : List Nat, (∀ b, LibAccMcsp.Mem b l → a ≠ b) → memB a l = false
  | [], _ => rfl
  | b :: l, h => by
    show (Nat.beq a b || memB a l) = false
    have hb : Nat.beq a b = false := by
      cases e : Nat.beq a b with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) (h b (Or.inl rfl))
    rw [hb, memB_false a l (fun c hc => h c (Or.inr hc))]; rfl

theorem dist_of_pw : ∀ l : List Nat, PW (fun a b => a ≠ b) l → DistL l
  | [], _ => trivial
  | a :: l, ⟨h1, h2⟩ => ⟨memB_false a l h1, dist_of_pw l h2⟩

/-- **Nechiporuk count for ACC0 formulas.** -/
theorem nech_count (inB : Nat → Bool) (g : AF) (F : (Nat → Bool) → Bool) (hg : ∀ x, evA x g = F x)
    (hd : dA inB g = true) (Zs : List (Nat → Bool))
    (hp : PW (fun z1 z2 => ∃ y, F (mix inB y z1) ≠ F (mix inB y z2)) Zs) :
    Zs.length ≤ 4 * (ndA g + 5) ^ (3 * blA inB g) := by
  have hz : ∀ z, fullC (ndA g + 3) (D inB z g) < 4 * (ndA g + 5) ^ (3 * blA inB g) := fun z => by
    have h1 := full_lt (ndA g + 3) (D inB z g) (entD inB z g)
    have hl := lenB inB z g hd
    match Nat.le.dest (Nat.le_trans (Nat.le_add_right _ 3) hl) with
    | ⟨k, e⟩ =>
      rw [← e]
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 4 (pow_mono (ndA g + 4) _ k))
  have hpw : PW (fun a b => a ≠ b) (LibAccMcsp.mapB (fun z => fullC (ndA g + 3) (D inB z g)) Zs) :=
    pw_map _ _ _ (fun z1 z2 h he => match h with
      | ⟨y, hy⟩ => sub_ne_D inB g F hg y z1 z2 hd hy
          (full_inj _ _ _ (lenD inB z1 z2 g) (entD inB z1 g) (entD inB z2 g) he)) Zs hp
  have hpg := pigeon _ _ (dist_of_pw _ hpw) (sub_map _ _ hz Zs)
  rw [len_map, len_rng] at hpg
  exact hpg

end LibAccNechCount

#print axioms LibAccNechCount.one_le_ndA
#print axioms LibAccNechCount.allLe_mono
#print axioms LibAccNechCount.allLe_app
#print axioms LibAccNechCount.fcnt_le
#print axioms LibAccNechCount.enc_le
#print axioms LibAccNechCount.c10_le
#print axioms LibAccNechCount.le3
#print axioms LibAccNechCount.entD
#print axioms LibAccNechCount.entDL
#print axioms LibAccNechCount.add_cancel_r
#print axioms LibAccNechCount.dm_uniq
#print axioms LibAccNechCount.code_inj
#print axioms LibAccNechCount.code_lt
#print axioms LibAccNechCount.full_inj
#print axioms LibAccNechCount.full_lt
#print axioms LibAccNechCount.pow_mono
#print axioms LibAccNechCount.beqr
#print axioms LibAccNechCount.len_rng
#print axioms LibAccNechCount.mem_rng
#print axioms LibAccNechCount.len_map
#print axioms LibAccNechCount.sub_map
#print axioms LibAccNechCount.memB_false
#print axioms LibAccNechCount.dist_of_pw
#print axioms LibAccNechCount.nech_count
