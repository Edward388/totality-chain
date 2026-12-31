/-
  lib/DetExpand.lean — T46 shared library, cycle 307 (G2a): row expansion of det(AB).

    nth l i, prodA A l (= Π_i A i l_i), choices r n (all lists of length r with values < n), rowsC B l D (row i < |l| is B l_i, the rest from D)
    expand       r ≤ n ⇒ det n (first r rows are rows of AB, the rest D) = Σ_{l ∈ choices r n} prodA A l · det n (rowsC B l D)
    det_mul_expand   det n (AB) = Σ_{l ∈ choices n n} prodA A l · det n (rows of B selected by l)
  (Next, G2b: det (B_l) = det (I_l) · det B; then with B = I, det(AB) = det A det B.)
  Lean 4 core only, no axioms.
-/
import lib.CramerRow
import lib.EulerFF

namespace LibDetExpand
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetRow LibDetDep LibCramerRow LibDetAlt

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

theorem nth_app_lt (k : Nat) : ∀ (l : List Nat) (i : Nat), i < l.length → nth (l ++ [k]) i = nth l i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_app_lt k l i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_eq (k : Nat) : ∀ (l : List Nat), nth (l ++ [k]) l.length = k
  | [] => rfl
  | _ :: l => nth_app_eq k l

theorem mem_app_or {x : List Nat} : ∀ {l m : List (List Nat)}, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h' =>
      cases mem_app_or h' with
      | inl h1 => exact Or.inl (.tail _ h1)
      | inr h2 => exact Or.inr h2

def bindL (f : List Nat → List (List Nat)) : List (List Nat) → List (List Nat)
  | [] => []
  | l :: ls => f l ++ bindL f ls

def choices (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => bindL (fun l => (rng n).map (fun k => l ++ [k])) (choices n r)

theorem mem_bindL {f : List Nat → List (List Nat)} {x : List Nat} : ∀ {ls : List (List Nat)},
    x ∈ bindL f ls → ∃ l, l ∈ ls ∧ x ∈ f l
  | [], h => nomatch h
  | l :: ls, h => by
    cases mem_app_or h with
    | inl h1 => exact ⟨l, .head _, h1⟩
    | inr h2 => obtain ⟨l', hl', hx⟩ := mem_bindL h2; exact ⟨l', .tail _ hl', hx⟩

theorem len_choices (n : Nat) : ∀ (r : Nat) (l : List Nat), l ∈ choices n r → l.length = r
  | 0, l, h => by cases h with
    | head => rfl
    | tail _ h' => exact nomatch h'
  | r + 1, l, h => by
    obtain ⟨l0, hl0, hx⟩ := mem_bindL h
    obtain ⟨k, _, e⟩ := LibEulerFF.mem_map_inv (fun k => l0 ++ [k]) hx
    rw [← e, LibEulerFF.len_app, len_choices n r l0 hl0]; rfl

variable {R : Type} (K : CRing R)

theorem sum_bindL (F : List Nat → R) (f : List Nat → List (List Nat)) : ∀ ls : List (List Nat),
    sum (toSemi K) F (bindL f ls) = sum (toSemi K) (fun l => sum (toSemi K) F (f l)) ls
  | [] => rfl
  | l :: ls => by
    show sum (toSemi K) F (f l ++ bindL f ls) = K.add _ _
    rw [sum_append, sum_bindL F f ls]; rfl

/-- Putting a linear combination of arbitrary vectors V into row k. -/
theorem det_setRow_lin (n : Nat) (M V : Nat → Nat → R) (k : Nat) (hk : k < n) (x : Nat → R) :
    ∀ m, det K n (setRow M k (fun j => comb K V x m j))
      = sum (toSemi K) (fun i => K.mul (x i) (det K n (setRow M k (V i)))) (rng m)
  | 0 => by
    show det K n (setRow M k (fun j => K.zero)) = K.zero
    exact det_row_zero K n _ k hk (fun j => setRow_k M k _ j)
  | m + 1 => by
    rw [sum_rng_succ, ← det_setRow_lin n M V k hk x m]
    have hsm : det K n (setRow M k (fun j => K.mul (x m) (V m j))) = K.mul (x m) (det K n (setRow M k (V m))) :=
      det_row_smul K n (setRow M k (V m)) _ k (x m) hk (fun j => by rw [setRow_k, setRow_k])
        (fun r j hr => by rw [setRow_o M k _ r j hr, setRow_o M k _ r j hr])
    rw [← hsm]
    exact det_row_add K n (setRow M k (fun j => comb K V x m j)) _ (setRow M k (fun j => K.mul (x m) (V m j))) k hk
      (fun j => by rw [setRow_k, setRow_k, setRow_k]; unfold comb; rw [sum_rng_succ]; rfl)
      (fun r j hr => by rw [setRow_o M k _ r j hr, setRow_o M k _ r j hr])
      (fun r j hr => by rw [setRow_o M k _ r j hr, setRow_o M k _ r j hr])

def prodI (A : Nat → Nat → R) : List Nat → Nat → R
  | [], _ => K.one
  | a :: l, i => K.mul (A i a) (prodI A l (i + 1))

def prodA (A : Nat → Nat → R) (l : List Nat) : R := prodI K A l 0

theorem prodI_snoc (A : Nat → Nat → R) (k : Nat) : ∀ (l : List Nat) (i : Nat),
    prodI K A (l ++ [k]) i = K.mul (prodI K A l i) (A (i + l.length) k)
  | [], i => by show K.mul (A i k) K.one = K.mul K.one (A (i + 0) k); rw [show i + 0 = i from rfl]; lib_ring
  | a :: l, i => by
    show K.mul (A i a) (prodI K A (l ++ [k]) (i + 1)) = K.mul (K.mul (A i a) (prodI K A l (i + 1))) (A (i + (l.length + 1)) k)
    rw [prodI_snoc A k l (i + 1), show i + 1 + l.length = i + (l.length + 1) by lib_nat]; lib_ring

def rowsC (B : Nat → Nat → R) (l : List Nat) (D : Nat → Nat → R) : Nat → Nat → R :=
  fun i j => cond (Nat.blt i l.length) (B (nth l i) j) (D i j)

/-- The first r rows are rows of AB. -/
def Mr (n : Nat) (A B : Nat → Nat → R) (r : Nat) (D : Nat → Nat → R) : Nat → Nat → R :=
  fun i j => cond (Nat.blt i r) (comb K B (A i) n j) (D i j)

theorem expand (n : Nat) (A B : Nat → Nat → R) : ∀ (r : Nat) (D : Nat → Nat → R), r ≤ n →
    det K n (Mr K n A B r D) = sum (toSemi K) (fun l => K.mul (prodA K A l) (det K n (rowsC B l D))) (choices n r)
  | 0, D, _ => by
    show det K n (Mr K n A B 0 D) = K.add (K.mul K.one (det K n (rowsC B [] D))) K.zero
    rw [det_ext K n (Mr K n A B 0 D) (rowsC B [] D) (fun i j _ _ => rfl)]; lib_ring
  | r + 1, D, hr => by
    let D' := setRow D r (fun j => comb K B (A r) n j)
    have hM : det K n (Mr K n A B (r + 1) D) = det K n (Mr K n A B r D') := det_ext K n _ _ (fun i j _ _ => by
      show cond (Nat.blt i (r + 1)) _ _ = cond (Nat.blt i r) _ (setRow D r _ i j)
      cases Nat.lt_or_ge i r with
      | inl h => rw [blt_true h, blt_true (Nat.lt_succ_of_lt h)]; rfl
      | inr h =>
        cases Nat.eq_or_lt_of_le h with
        | inl e => rw [← e, blt_true (Nat.lt_succ_self r), blt_false (Nat.le_refl r), setRow_k]; rfl
        | inr g =>
          rw [blt_false (Nat.succ_le_of_lt g), blt_false (Nat.le_of_lt g), setRow_o D r _ i j (Nat.ne_of_gt g)])
    rw [hM, expand n A B r D' (Nat.le_of_succ_le hr)]
    show _ = sum (toSemi K) _ (bindL _ (choices n r))
    rw [sum_bindL]
    apply sum_ext_mem (toSemi K); intro l hl
    have hlen := len_choices n r l hl
    have hrow : det K n (rowsC B l D') = det K n (setRow (rowsC B l D) r (fun j => comb K B (A r) n j)) :=
      det_ext K n _ _ (fun i j _ _ => by
        show cond (Nat.blt i l.length) _ (setRow D r _ i j) = setRow (rowsC B l D) r _ i j
        cases Nat.lt_or_ge i r with
        | inl h =>
          rw [hlen, blt_true h, setRow_o (rowsC B l D) r _ i j (Nat.ne_of_lt h)]
          show _ = cond (Nat.blt i l.length) _ _; rw [hlen, blt_true h]; rfl
        | inr h =>
          rw [hlen, blt_false h]
          cases Nat.eq_or_lt_of_le h with
          | inl e => rw [← e, setRow_k, setRow_k]; rfl
          | inr g => rw [setRow_o D r _ i j (Nat.ne_of_gt g), setRow_o (rowsC B l D) r _ i j (Nat.ne_of_gt g)]
                     show _ = cond (Nat.blt i l.length) _ _; rw [hlen, blt_false h])
    rw [hrow, det_setRow_lin K n (rowsC B l D) B r (Nat.lt_of_succ_le hr) (A r) n]
    rw [show K.mul (prodA K A l) (sum (toSemi K) (fun i => K.mul (A r i) (det K n (setRow (rowsC B l D) r (B i)))) (rng n))
      = sum (toSemi K) (fun i => K.mul (prodA K A l) (K.mul (A r i) (det K n (setRow (rowsC B l D) r (B i))))) (rng n)
      from mul_sum (toSemi K) _ _ _]
    rw [sum_map]
    apply sum_ext (toSemi K); intro k
    have hp : prodA K A (l ++ [k]) = K.mul (prodA K A l) (A r k) := by
      unfold prodA; rw [prodI_snoc, show 0 + l.length = r by rw [hlen]; lib_nat]
    have hd : det K n (setRow (rowsC B l D) r (B k)) = det K n (rowsC B (l ++ [k]) D) := det_ext K n _ _ (fun i j _ _ => by
      show _ = cond (Nat.blt i (l ++ [k]).length) _ _
      rw [LibEulerFF.len_app, show l.length + [k].length = r + 1 by rw [hlen]; rfl]
      cases Nat.lt_or_ge i r with
      | inl h =>
        rw [setRow_o (rowsC B l D) r _ i j (Nat.ne_of_lt h), blt_true (Nat.lt_succ_of_lt h), nth_app_lt k l i (by rw [hlen]; exact h)]
        show cond (Nat.blt i l.length) _ _ = _; rw [hlen, blt_true h]
      | inr h =>
        cases Nat.eq_or_lt_of_le h with
        | inl e => rw [← e, setRow_k, blt_true (Nat.lt_succ_self _), show r = l.length from hlen.symm, nth_app_eq]; rfl
        | inr g =>
          rw [setRow_o (rowsC B l D) r _ i j (Nat.ne_of_gt g), blt_false (Nat.succ_le_of_lt g)]
          show cond (Nat.blt i l.length) _ _ = _; rw [hlen, blt_false h]; rfl)
    rw [hp, hd]; lib_ring

/-- **Expansion of det(AB).** -/
theorem det_mul_expand (n : Nat) (A B : Nat → Nat → R) :
    det K n (mmul (toSemi K) n A B) = sum (toSemi K) (fun l => K.mul (prodA K A l) (det K n (rowsC B l B))) (choices n n) := by
  rw [← expand K n A B n B (Nat.le_refl n)]
  exact det_ext K n _ _ (fun i j hi _ => by
    show _ = cond (Nat.blt i n) _ _
    rw [blt_true hi]; rfl)

end LibDetExpand

#print axioms LibDetExpand.len_choices
#print axioms LibDetExpand.expand
#print axioms LibDetExpand.det_mul_expand

#print axioms LibDetExpand.nth_app_lt
#print axioms LibDetExpand.nth_app_eq
#print axioms LibDetExpand.mem_app_or
#print axioms LibDetExpand.mem_bindL
#print axioms LibDetExpand.sum_bindL
#print axioms LibDetExpand.det_setRow_lin
#print axioms LibDetExpand.prodI_snoc
