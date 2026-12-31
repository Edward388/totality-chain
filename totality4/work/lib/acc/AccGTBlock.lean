/-
  lib/acc/AccGTBlock.lean — T46 shared library, P vs NP cell 5' (round 1638, MixLB route (1), step 3): the candidate
  classes of one greedy round of the deterministic Grolmusz–Tardos clustering (SIAM J. Comput. 29 (2000), Lemma 3.4,
  p. 1214). chooseL l k lists the k-element sublists of l; their number cB |l| k depends only on |l| (len_chooseL) and
  is positive for k <= |l| (cB_pos). If every element of l has a key below K and |l| > K (m - 1), some key v is
  carried by at least m elements (big_key, by AccGTAvg.ex_ge_avg on the key counts, sum_counts), and the first m of
  them form a candidate on which the key is constant (mono_exists, take_filter_mem). With the key of a variable = its
  t coefficients modulo m (AccGTForms.enc) this is a class that every one of the t forms ignores modulo m.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTIter
import lib.ListLemmas

namespace LibAccGTBlock
open LibAccGTAvg
open LibList (rangeL len_rangeL)

/-- the k-element sublists. -/
def chooseL : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | _ :: _, 0 => [[]]
  | a :: l, k + 1 => (chooseL l k).map (List.cons a) ++ chooseL l (k + 1)

def cB : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => cB n k + cB n (k + 1)

theorem len_chooseL : ∀ (l : List Nat) (k : Nat), (chooseL l k).length = cB l.length k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | a :: l, k + 1 => by
    show ((chooseL l k).map (List.cons a) ++ chooseL l (k + 1)).length = cB l.length k + cB l.length (k + 1)
    rw [LibList.len_append, LibList.len_map, len_chooseL l k, len_chooseL l (k + 1)]

theorem cB_pos : ∀ (n k : Nat), k ≤ n → 0 < cB n k
  | 0, 0, _ => Nat.succ_pos 0
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => Nat.succ_pos 0
  | n + 1, k + 1, h => Nat.lt_of_lt_of_le (cB_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

def filterB (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | a :: l => cond (p a) (a :: filterB p l) (filterB p l)

def takeL : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: l => a :: takeL k l

theorem mem_map_cons (a : Nat) (s : List Nat) : ∀ L : List (List Nat), s ∈ L → a :: s ∈ L.map (List.cons a)
  | [], h => absurd h List.not_mem_nil
  | u :: L, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_cons a s L h')

theorem nil_mem (l : List Nat) : [] ∈ chooseL l 0 := by
  cases l
  · exact List.Mem.head _
  · exact List.Mem.head _

/-- **the first k elements of a filter form a candidate.** -/
theorem take_filter_mem (p : Nat → Bool) : ∀ (l : List Nat) (k : Nat), k ≤ (filterB p l).length →
    takeL k (filterB p l) ∈ chooseL l k
  | l, 0, _ => nil_mem l
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a :: l, k + 1, h => by
    revert h
    show k + 1 ≤ (cond (p a) (a :: filterB p l) (filterB p l)).length →
      takeL (k + 1) (cond (p a) (a :: filterB p l) (filterB p l)) ∈ (chooseL l k).map (List.cons a) ++ chooseL l (k + 1)
    cases p a
    · intro h; exact LibList.mem_append_r _ (take_filter_mem p l (k + 1) h)
    · intro h
      exact LibList.mem_append_l _ (mem_map_cons a _ _ (take_filter_mem p l k (Nat.le_of_succ_le_succ h)))

theorem mem_takeL : ∀ (k : Nat) (l : List Nat) (x : Nat), x ∈ takeL k l → x ∈ l
  | 0, _, _, h => absurd h List.not_mem_nil
  | _ + 1, [], _, h => absurd h List.not_mem_nil
  | k + 1, a :: l, x, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (mem_takeL k l x h')

theorem mem_filterB (p : Nat → Bool) (x : Nat) : ∀ l : List Nat, x ∈ filterB p l → p x = true ∧ x ∈ l
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    revert h
    show x ∈ cond (p a) (a :: filterB p l) (filterB p l) → p x = true ∧ x ∈ a :: l
    cases hp : p a
    · intro h
      exact ⟨(mem_filterB p x l h).1, List.Mem.tail a (mem_filterB p x l h).2⟩
    · intro h
      cases h with
      | head => exact ⟨hp, List.Mem.head _⟩
      | tail _ h' => exact ⟨(mem_filterB p x l h').1, List.Mem.tail a (mem_filterB p x l h').2⟩

theorem sumC_app {B : Type} (f : B → Nat) : ∀ A C : List B, sumC f (A ++ C) = sumC f A + sumC f C
  | [], C => (Nat.zero_add _).symm
  | c :: A, C => by
    show f c + sumC f (A ++ C) = f c + sumC f A + sumC f C
    rw [sumC_app f A C, Nat.add_assoc]

theorem beq_ne {x v : Nat} (h : x ≠ v) : Nat.beq x v = false := by
  cases hb : Nat.beq x v with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- the indicator of one value adds up to 1 over the values below K. -/
theorem sum_ind (x : Nat) : ∀ K, x < K → sumC (fun v => ib (Nat.beq x v)) (rangeL K) = 1
  | 0, h => absurd h (Nat.not_lt_zero x)
  | K + 1, h => by
    show sumC (fun v => ib (Nat.beq x v)) (rangeL K ++ [K]) = 1
    rw [sumC_app]
    show sumC (fun v => ib (Nat.beq x v)) (rangeL K) + (ib (Nat.beq x K) + 0) = 1
    cases LibAccGTIter.lt_succ_cases h with
    | inl e =>
      rw [e, LibMod.beq_self, sum_zero K]; rfl
    | inr h' => rw [sum_ind x K h', beq_ne (fun e => by rw [e] at h'; exact Nat.lt_irrefl K h')]; rfl
where
  sum_zero : ∀ R, sumC (fun v => ib (Nat.beq (R) v)) (rangeL R) = 0 := fun R => zero_aux R R (Nat.le_refl R)
  zero_aux : ∀ R J, J ≤ R → sumC (fun v => ib (Nat.beq R v)) (rangeL J) = 0
    | _, 0, _ => rfl
    | R, J + 1, hJ => by
      show sumC (fun v => ib (Nat.beq R v)) (rangeL J ++ [J]) = 0
      rw [sumC_app, zero_aux R J (Nat.le_of_succ_le hJ)]
      show 0 + (ib (Nat.beq R J) + 0) = 0
      rw [beq_ne (fun e => by rw [e] at hJ; exact Nat.not_succ_le_self J hJ)]; rfl

theorem sumC_congr {B : Type} (f g : B → Nat) (h : ∀ b, f b = g b) : ∀ Cs : List B, sumC f Cs = sumC g Cs
  | [] => rfl
  | c :: Cs => by show f c + sumC f Cs = g c + sumC g Cs; rw [h c, sumC_congr f g h Cs]

/-- **the key counts add up to |l|.** -/
theorem sum_counts (key : Nat → Nat) (K : Nat) : ∀ l : List Nat, (∀ x, x ∈ l → key x < K) →
    sumC (fun v => (filterB (fun i => Nat.beq (key i) v) l).length) (rangeL K) = l.length
  | [], _ => zero_sum K
  | a :: l, h => by
    have e : ∀ v, (filterB (fun i => Nat.beq (key i) v) (a :: l)).length =
        ib (Nat.beq (key a) v) + (filterB (fun i => Nat.beq (key i) v) l).length := fun v => by
      show (cond (Nat.beq (key a) v) (a :: filterB (fun i => Nat.beq (key i) v) l) (filterB (fun i => Nat.beq (key i) v) l)).length = _
      cases Nat.beq (key a) v
      · exact (Nat.zero_add _).symm
      · exact Nat.add_comm _ _
    rw [sumC_congr _ _ e, sumC_add, sum_ind (key a) K (h a (List.Mem.head l)),
      sum_counts key K l (fun x hx => h x (List.Mem.tail a hx))]
    exact Nat.add_comm _ _
where
  zero_sum : ∀ J, sumC (fun v => (filterB (fun i => Nat.beq (key i) v) []).length) (rangeL J) = 0
    | 0 => rfl
    | J + 1 => by
      show sumC _ (rangeL J ++ [J]) = 0
      rw [sumC_app, zero_sum J]; rfl

/-- **some key is carried by at least m elements.** -/
theorem big_key (key : Nat → Nat) (K m : Nat) (hK : 0 < K) (l : List Nat) (hl : ∀ x, x ∈ l → key x < K)
    (hlen : K * (m - 1) < l.length) (hm : 1 ≤ m) :
    ∃ v, m ≤ (filterB (fun i => Nat.beq (key i) v) l).length := by
  obtain ⟨v, _, hv⟩ := ex_ge_avg (fun v => (filterB (fun i => Nat.beq (key i) v) l).length) l.length (rangeL K)
    (by rw [len_rangeL]; exact hK) (Nat.le_of_eq (sum_counts key K l hl).symm)
  rw [len_rangeL] at hv
  refine ⟨v, ?_⟩
  obtain ⟨m', hm'⟩ := Nat.le.dest hm
  rw [← hm'] at hlen ⊢
  have hlen' : K * m' < K * (filterB (fun i => Nat.beq (key i) v) l).length := by
    have e : 1 + m' - 1 = m' := by rw [Nat.add_comm]; rfl
    rw [e] at hlen
    exact Nat.lt_of_lt_of_le hlen hv
  generalize (filterB (fun i => Nat.beq (key i) v) l).length = c at hlen' ⊢
  rw [Nat.add_comm]
  exact Nat.lt_of_not_le (fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlen' (Nat.mul_le_mul_left K hc)))

/-- **a monochromatic candidate exists.** -/
theorem mono_exists (key : Nat → Nat) (K m : Nat) (hK : 0 < K) (l : List Nat) (hl : ∀ x, x ∈ l → key x < K)
    (hlen : K * (m - 1) < l.length) (hm : 1 ≤ m) :
    ∃ s v, s ∈ chooseL l m ∧ ∀ x, x ∈ s → key x = v := by
  obtain ⟨v, hv⟩ := big_key key K m hK l hl hlen hm
  refine ⟨takeL m (filterB (fun i => Nat.beq (key i) v) l), v, take_filter_mem _ l m hv, fun x hx => ?_⟩
  exact Nat.eq_of_beq_eq_true (mem_filterB _ x l (mem_takeL m _ x hx)).1

end LibAccGTBlock

#print axioms LibAccGTBlock.len_chooseL
#print axioms LibAccGTBlock.cB_pos
#print axioms LibAccGTBlock.mem_map_cons
#print axioms LibAccGTBlock.nil_mem
#print axioms LibAccGTBlock.take_filter_mem
#print axioms LibAccGTBlock.mem_takeL
#print axioms LibAccGTBlock.mem_filterB
#print axioms LibAccGTBlock.sumC_app
#print axioms LibAccGTBlock.beq_ne
#print axioms LibAccGTBlock.sum_ind
#print axioms LibAccGTBlock.sumC_congr
#print axioms LibAccGTBlock.sum_counts
#print axioms LibAccGTBlock.big_key
#print axioms LibAccGTBlock.mono_exists
