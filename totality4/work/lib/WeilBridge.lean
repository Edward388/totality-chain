/-
  lib/WeilBridge.lean — T46 shared library: list matrices (lang/WeilLin, agent1's Weil cohomology ground)
  agree entrywise with the function matrices of LibMat, so the determinant, trace and Kronecker theorems of
  lib_shared apply to them.
    atL d l i               entry i of a list (default d past the end)
    toF A i j              entry (i, j) of a list matrix A (0 past the end)
    dot_eq                 dot x y = Σ_{k<n} x_k y_k   (|x| = |y| = n)
    mm_eq                  toF (mm c A B) i j = LibMat.mmul n (toF A) (toF B) i j   (i < |A|, j < c, |A_i| = n, |B| = n)
    idM_eq                 toF (idM n) i j = LibMat.ident i j   (i, j < n)
    tr_eq                  toF (tr c B) j k = toF B k j   (j < c, k < |B|)
    dims_mm, dims_idM, dims_tr   shapes of mm, idM, tr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Matrix
import lang.WeilLin

namespace LibWeilBridge
open DetChain LibSemi LibSum LibLegSum LibMat WeilLin

section Gen
variable {α β : Type}

def atL (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => atL d xs n

theorem len_app : ∀ l m : List α, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app l m, Nat.succ_add]

theorem len_map (g : α → β) : ∀ l : List α, (l.map g).length = l.length
  | [] => rfl
  | a :: l => by
    show (l.map g).length + 1 = l.length + 1
    rw [len_map g l]

theorem map_app (g : α → β) : ∀ l m : List α, (l ++ m).map g = l.map g ++ m.map g
  | [], _ => rfl
  | a :: l, m => by
    show g a :: (l ++ m).map g = g a :: (l.map g ++ m.map g)
    rw [map_app g l m]

theorem len_rng : ∀ n, (rng n).length = n
  | 0 => rfl
  | n + 1 => by
    show (rng n ++ [n]).length = n + 1
    rw [len_app, len_rng n]; rfl

theorem at_map (d : α) (d' : β) (g : α → β) : ∀ (l : List α) (i : Nat), i < l.length → atL d' (l.map g) i = g (atL d l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => at_map d d' g l i (Nat.lt_of_succ_lt_succ h)

theorem at_app_l (d : α) : ∀ (l m : List α) (i : Nat), i < l.length → atL d (l ++ m) i = atL d l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, m, i + 1, h => at_app_l d l m i (Nat.lt_of_succ_lt_succ h)

theorem at_app_r (d : α) : ∀ (l m : List α) (i : Nat), atL d (l ++ m) (l.length + i) = atL d m i
  | [], m, i => by
    show atL d m (0 + i) = atL d m i
    rw [Nat.zero_add]
  | a :: l, m, i => by
    show atL d (a :: (l ++ m)) (l.length + 1 + i) = atL d m i
    rw [Nat.succ_add]; exact at_app_r d l m i

theorem at_rng_map (d : α) (f : Nat → α) : ∀ n j, j < n → atL d ((rng n).map f) j = f j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    show atL d ((rng n ++ [n]).map f) j = f j
    rw [map_app]
    show atL d ((rng n).map f ++ [f n]) j = f j
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl =>
      rw [at_app_l d _ _ j (by rw [len_map, len_rng]; exact hl)]
      exact at_rng_map d f n j hl
    | inr he =>
      have e := at_app_r d ((rng n).map f) [f n] 0
      rw [len_map, len_rng, Nat.add_zero] at e
      rw [he, e]; rfl

theorem mem_app_or {x : α} : ∀ (l m : List α), x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or l m h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem rng_lt (k : Nat) : ∀ n, k ∈ rng n → k < n
  | 0, h => nomatch h
  | n + 1, h => by
    cases mem_app_or (rng n) [n] h with
    | inl h1 => exact Nat.lt_trans (rng_lt k n h1) (Nat.lt_succ_self n)
    | inr h2 =>
      cases h2 with
      | head => exact Nat.lt_succ_self _
      | tail _ h3 => exact nomatch h3

theorem mem_map_ex (g : α → β) : ∀ (l : List α) (y : β), y ∈ l.map g → ∃ x, x ∈ l ∧ g x = y
  | [], _, h => nomatch h
  | a :: l, y, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map_ex g l y h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

theorem beq_self : ∀ i : Nat, (i == i) = true
  | 0 => rfl
  | i + 1 => beq_self i

theorem range_loop : ∀ n (acc : List Nat), List.range.loop n acc = rng n ++ acc
  | 0, acc => rfl
  | n + 1, acc => by
    show List.range.loop n (n :: acc) = (rng n ++ [n]) ++ acc
    rw [range_loop n (n :: acc), app_assoc]; rfl

theorem range_eq (n : Nat) : List.range n = rng n := by
  show List.range.loop n [] = rng n
  rw [range_loop, app_nil]

end Gen

section Ring
variable {S : Type} (K : CRing S)

def toF (A : List (List S)) (i j : Nat) : S := nthD K (atL [] A i) j

theorem nthD_at : ∀ (l : List S) (j : Nat), nthD K l j = atL K.zero l j
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => nthD_at l j

theorem sum_shift (f : Nat → S) : ∀ n,
    sum (toSemi K) f (rng (n + 1)) = K.add (f 0) (sum (toSemi K) (fun k => f (k + 1)) (rng n))
  | 0 => rfl
  | n + 1 => by
    rw [sum_rng_succ (toSemi K) f (n + 1), sum_shift f n, sum_rng_succ (toSemi K) (fun k => f (k + 1)) n]
    exact K.add_assoc _ _ _

theorem dot_eq : ∀ (n : Nat) (x y : List S), x.length = n → y.length = n →
    dot K x y = sum (toSemi K) (fun k => K.mul (nthD K x k) (nthD K y k)) (rng n)
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => nomatch h
  | 0, _ :: _, _, h, _ => nomatch h
  | _ + 1, [], _, h, _ => nomatch h
  | _ + 1, _ :: _, [], _, h => nomatch h
  | n + 1, a :: x, b :: y, hx, hy => by
    show K.add (K.mul a b) (dot K x y) = _
    rw [sum_shift K _ n, dot_eq n x y (Nat.succ.inj hx) (Nat.succ.inj hy)]
    rfl

theorem len_col (j : Nat) (B : List (List S)) : (col K j B).length = B.length := len_map _ B

theorem at_col (j : Nat) (B : List (List S)) (k : Nat) (hk : k < B.length) :
    nthD K (col K j B) k = toF K B k j := by
  rw [nthD_at]
  exact at_map [] K.zero (fun r => nthD K r j) B k hk

theorem at_tr (c : Nat) (B : List (List S)) (j : Nat) (hj : j < c) : atL [] (tr K c B) j = col K j B := by
  show atL [] ((List.range c).map (fun j => col K j B)) j = col K j B
  rw [range_eq]; exact at_rng_map [] _ c j hj

theorem len_tr (c : Nat) (B : List (List S)) : (tr K c B).length = c := by
  show ((List.range c).map (fun j => col K j B)).length = c
  rw [len_map, range_eq, len_rng]

theorem tr_eq (c : Nat) (B : List (List S)) (j k : Nat) (hj : j < c) (hk : k < B.length) :
    toF K (tr K c B) j k = toF K B k j := by
  show nthD K (atL [] (tr K c B) j) k = _
  rw [at_tr K c B j hj]; exact at_col K j B k hk

theorem mm_eq (c n : Nat) (A B : List (List S)) (i j : Nat) (hi : i < A.length) (hj : j < c)
    (hA : (atL [] A i).length = n) (hB : B.length = n) :
    toF K (mm K c A B) i j = mmul (toSemi K) n (toF K A) (toF K B) i j := by
  show nthD K (atL [] (A.map (fun r => (tr K c B).map (fun cl => dot K r cl))) i) j = _
  rw [at_map [] [] _ A i hi, nthD_at,
    at_map [] K.zero (fun cl => dot K (atL [] A i) cl) (tr K c B) j (by rw [len_tr]; exact hj),
    at_tr K c B j hj, dot_eq K n _ _ hA (by rw [len_col]; exact hB)]
  show _ = sum (toSemi K) (fun k => K.mul (toF K A i k) (toF K B k j)) (rng n)
  apply sum_ext_mem; intro k hk
  have hk' : k < B.length := by
    rw [hB]; exact rng_lt k n hk
  show K.mul (nthD K (atL [] A i) k) (nthD K (col K j B) k) = K.mul (nthD K (atL [] A i) k) (toF K B k j)
  rw [at_col K j B k hk']

theorem idM_eq (n i j : Nat) (hi : i < n) (hj : j < n) :
    toF K (idM K n) i j = ident (toSemi K) i j := by
  show nthD K (atL [] ((List.range n).map (fun i => (List.range n).map (fun j => if i == j then K.one else K.zero))) i) j = _
  rw [range_eq, at_rng_map [] _ n i hi, nthD_at, at_rng_map K.zero _ n j hj]
  show (if i == j then K.one else K.zero) = cond (decide (i = j)) K.one K.zero
  cases h : decide (i = j) with
  | true =>
    have e : i = j := of_decide_eq_true h
    subst e
    have b : (i == i) = true := beq_self i
    rw [b]; rfl
  | false =>
    have e : (i == j) = false := by
      cases hb : (i == j) with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (of_decide_eq_false h)
    rw [e]; rfl

theorem dims_mm (r n c : Nat) (A B : List (List S)) (hA : Dims r n A) : Dims r c (mm K c A B) := by
  refine ⟨?_, ?_⟩
  · show (A.map _).length = r
    rw [len_map]; exact hA.1
  · intro row hrow
    show row.length = c
    have : ∃ r0, r0 ∈ A ∧ (tr K c B).map (fun cl => dot K r0 cl) = row := mem_map_ex _ A row hrow
    obtain ⟨r0, _, e⟩ := this
    rw [← e, len_map, len_tr]

end Ring

end LibWeilBridge

#print axioms LibWeilBridge.len_app
#print axioms LibWeilBridge.len_map
#print axioms LibWeilBridge.map_app
#print axioms LibWeilBridge.len_rng
#print axioms LibWeilBridge.at_map
#print axioms LibWeilBridge.at_app_l
#print axioms LibWeilBridge.at_app_r
#print axioms LibWeilBridge.at_rng_map
#print axioms LibWeilBridge.mem_app_or
#print axioms LibWeilBridge.rng_lt
#print axioms LibWeilBridge.mem_map_ex
#print axioms LibWeilBridge.range_loop
#print axioms LibWeilBridge.beq_self
#print axioms LibWeilBridge.range_eq
#print axioms LibWeilBridge.nthD_at
#print axioms LibWeilBridge.sum_shift
#print axioms LibWeilBridge.dot_eq
#print axioms LibWeilBridge.len_col
#print axioms LibWeilBridge.at_col
#print axioms LibWeilBridge.at_tr
#print axioms LibWeilBridge.len_tr
#print axioms LibWeilBridge.tr_eq
#print axioms LibWeilBridge.mm_eq
#print axioms LibWeilBridge.idM_eq
#print axioms LibWeilBridge.dims_mm
