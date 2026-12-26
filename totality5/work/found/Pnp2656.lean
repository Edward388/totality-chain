/-
  T330 piece 2656. found/Pnp2656 -- H67 path (i), piece K6d-9: the consistent circuits as a flat list of bit strings.
  The counter of Pnp2654 counts a list of distinct strings. The circuits of R consistent with ps are written as the
  w-bit binary codes of their positions in R (idxL): the list has exactly |filt p R| entries (cnt_idx, so its size
  is Ec f R ps), each of length w (len_idx), and when |R| <= 2^w no code repeats (flat_idx, Owf35.Flat), so its
  number of equal pairs equals its size (hypothesis hD of Pnp2644.thr_word).
    * len_bitsW, lt2, beqL_eq, dv_lt, md_eq, bitsW_inj, cnt_idx, mem_idx, cnt_none, beqL_ne, flat_idx, len_idx, d_idx.
  CIC dependence: none.
-/
import found.Pnp2655
namespace Found.Pnp2656
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp8 (InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)

/-- The w-bit binary code of a, low bit first. -/
def bitsW : Nat -> Nat -> List Bool
  | 0, _ => []
  | w + 1, a => Nat.beq (md 2 a) 1 :: bitsW w (dv 2 a)

theorem len_bitsW : forall w a, (bitsW w a).length = w
  | 0, _ => rfl
  | w + 1, a => congrArg (fun q => q + 1) (len_bitsW w (dv 2 a))

theorem lt2 (x : Nat) (h : x < 2) : x = 0 \/ x = 1 := by
  cases x with
  | zero => exact Or.inl rfl
  | succ y =>
    cases y with
    | zero => exact Or.inr rfl
    | succ z => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero z)

theorem beqL_eq : forall a b : List Bool, beqL a b = true -> a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    have h' : ((x == y) && beqL a b) = true := h
    cases ex : (x == y) with
    | false => rw [ex] at h'; exact nomatch h'
    | true =>
      rw [ex] at h'
      have e1 : x = y := by cases x <;> cases y <;> first | rfl | exact nomatch ex
      rw [e1, beqL_eq a b h']

theorem dv_lt (a w : Nat) (h : a < pow2 (w + 1)) : dv 2 a < pow2 w := by
  have hs := LibMod.spec 2 a
  cases Found.Pnp2559.lt_or_ge' (dv 2 a) (pow2 w) with
  | inl hl => exact hl
  | inr hg =>
    apply False.elim
    have h1 : pow2 w + pow2 w ≤ a := by
      rw [hs]
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      have e : 2 * dv 2 a = dv 2 a + dv 2 a := Nat.two_mul _
      rw [e]; exact Nat.add_le_add hg hg
    exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le h h1)

theorem md_eq (a b : Nat) (h : Nat.beq (md 2 a) 1 = Nat.beq (md 2 b) 1) : md 2 a = md 2 b := by
  have p2 : 0 < 2 := Nat.succ_pos 1
  cases lt2 _ (LibMod.md_lt p2 a) with
  | inl ha =>
    cases lt2 _ (LibMod.md_lt p2 b) with
    | inl hb => rw [ha, hb]
    | inr hb => rw [ha, hb] at h; exact nomatch h
  | inr ha =>
    cases lt2 _ (LibMod.md_lt p2 b) with
    | inl hb => rw [ha, hb] at h; exact nomatch h
    | inr hb => rw [ha, hb]

/-- **Codes below 2^w are distinct.** -/
theorem bitsW_inj : forall (w a b : Nat), a < pow2 w -> b < pow2 w -> bitsW w a = bitsW w b -> a = b
  | 0, a, b, ha, hb, _ => by
    cases lt2 a (Nat.lt_succ_of_lt ha) with
    | inl e1 =>
      cases lt2 b (Nat.lt_succ_of_lt hb) with
      | inl e2 => rw [e1, e2]
      | inr e2 => rw [e2] at hb; exact absurd hb (Nat.lt_irrefl 1)
    | inr e1 => rw [e1] at ha; exact absurd ha (Nat.lt_irrefl 1)
  | w + 1, a, b, ha, hb, h => by
    have h' : (Nat.beq (md 2 a) 1 :: bitsW w (dv 2 a)) = (Nat.beq (md 2 b) 1 :: bitsW w (dv 2 b)) := h
    injection h' with h1 h2
    have ed := bitsW_inj w (dv 2 a) (dv 2 b) (dv_lt a w ha) (dv_lt b w hb) h2
    rw [LibMod.spec 2 a, LibMod.spec 2 b, ed, md_eq a b h1]

/-- The codes of the positions i, i+1, ... of the entries of R that satisfy p. -/
def idxL {A : Type} (w : Nat) (p : A -> Bool) : Nat -> List A -> List (List Bool)
  | _, [] => []
  | i, V :: R => cond (p V) (bitsW w i :: idxL w p (i + 1) R) (idxL w p (i + 1) R)

theorem cnt_idx {A : Type} (w : Nat) (p : A -> Bool) : forall (i : Nat) (R : List A),
    count (fun _ => true) (idxL w p i R) = (Found.Pnp2607.filt p R).length
  | _, [] => rfl
  | i, V :: R => by
    show count (fun _ => true) (cond (p V) (bitsW w i :: idxL w p (i + 1) R) (idxL w p (i + 1) R)) =
      (cond (p V) (V :: Found.Pnp2607.filt p R) (Found.Pnp2607.filt p R)).length
    cases p V with
    | false => exact cnt_idx w p (i + 1) R
    | true =>
      show count _ (idxL w p (i + 1) R) + 1 = (Found.Pnp2607.filt p R).length + 1
      rw [cnt_idx w p (i + 1) R]

theorem mem_idx {A : Type} (w : Nat) (p : A -> Bool) : forall (i : Nat) (R : List A) (x : List Bool),
    InL x (idxL w p i R) -> Exists fun j => i ≤ j /\ j < i + R.length /\ x = bitsW w j
  | _, [], _, h => nomatch h
  | i, V :: R, x, h => by
    have key : InL x (idxL w p (i + 1) R) -> Exists fun j => i ≤ j /\ j < i + (R.length + 1) /\ x = bitsW w j :=
      fun h2 => by
        obtain ⟨j, hj1, hj2, e⟩ := mem_idx w p (i + 1) R x h2
        refine ⟨j, Nat.le_of_succ_le hj1, ?_, e⟩
        rw [<- Nat.add_assoc, Nat.add_right_comm]; exact hj2
    have h' : InL x (cond (p V) (bitsW w i :: idxL w p (i + 1) R) (idxL w p (i + 1) R)) := h
    cases ep : p V with
    | false => rw [ep] at h'; exact key h'
    | true =>
      rw [ep] at h'
      cases h' with
      | inl e => exact ⟨i, Nat.le_refl i, Nat.lt_add_of_pos_right (Nat.succ_pos _), e⟩
      | inr h2 => exact key h2

theorem cnt_none (x : List Bool) : forall L : List (List Bool), (forall y, InL y L -> beqL y x = false) ->
    count (fun y => beqL y x) L = 0
  | [], _ => rfl
  | y :: L, h => by
    show count _ L + cond (beqL y x) 1 0 = 0
    rw [h y (Or.inl rfl), cnt_none x L (fun z hz => h z (Or.inr hz))]
    rfl

theorem beqL_ne (a b : List Bool) (h : a ≠ b) : beqL a b = false := by
  cases e : beqL a b with
  | false => rfl
  | true => exact absurd (beqL_eq a b e) h

/-- **No code repeats when |R| <= 2^w.** -/
theorem flat_idx {A : Type} (w : Nat) (p : A -> Bool) : forall (i : Nat) (R : List A), i + R.length ≤ pow2 w ->
    Found.Owf35.Flat (idxL w p i R)
  | _, [], _, _, h => nomatch h
  | i, V :: R, hR, x, h => by
    have hR' : i + 1 + R.length ≤ pow2 w := by rw [Nat.add_right_comm, Nat.add_assoc]; exact hR
    show count (fun x' => beqL x' x) (cond (p V) (bitsW w i :: idxL w p (i + 1) R) (idxL w p (i + 1) R)) = 1
    have h' : InL x (cond (p V) (bitsW w i :: idxL w p (i + 1) R) (idxL w p (i + 1) R)) := h
    cases ep : p V with
    | false => rw [ep] at h'; exact flat_idx w p (i + 1) R hR' x h'
    | true =>
      rw [ep] at h'
      show count (fun x' => beqL x' x) (idxL w p (i + 1) R) + cond (beqL (bitsW w i) x) 1 0 = 1
      cases h' with
      | inl e =>
        rw [e, Found.Pnp2654.beqL_self]
        rw [cnt_none _ _ (fun y hy => by
          obtain ⟨j, hj1, hj2, ey⟩ := mem_idx w p (i + 1) R y hy
          rw [ey]
          apply beqL_ne
          intro eq
          have := bitsW_inj w j i (Nat.lt_of_lt_of_le hj2 hR') (Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
            (Nat.le_trans (Nat.le_add_right _ _) hR')) eq
          rw [this] at hj1
          exact Nat.not_succ_le_self i hj1)]
        rfl
      | inr h2 =>
        rw [flat_idx w p (i + 1) R hR' x h2]
        obtain ⟨j, hj1, hj2, ex⟩ := mem_idx w p (i + 1) R x h2
        rw [ex]
        have hne : bitsW w i ≠ bitsW w j := fun eq => by
          have := bitsW_inj w i j (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans (Nat.le_add_right _ _) hR'))
            (Nat.lt_of_lt_of_le hj2 hR') eq
          rw [<- this] at hj1
          exact Nat.not_succ_le_self i hj1
        rw [beqL_ne _ _ hne]
        rfl

theorem len_idx {A : Type} (w : Nat) (p : A -> Bool) (i : Nat) (R : List A) :
    forall x, InL x (idxL w p i R) -> x.length = w := fun x h => by
  obtain ⟨j, _, _, e⟩ := mem_idx w p i R x h
  rw [e]; exact len_bitsW w j

/-- **The hypothesis hD of thr_word.** -/
theorem d_idx {A : Type} (w : Nat) (p : A -> Bool) (R : List A) (hR : R.length ≤ pow2 w) :
    Found.Owf8.sumL (fun z => count (fun z' => beqL z' z) (idxL w p 0 R)) (idxL w p 0 R) =
      count (fun _ => true) (idxL w p 0 R) :=
  Found.Owf35.coll_flat _ (flat_idx w p 0 R (by rw [Nat.zero_add]; exact hR))

end Found.Pnp2656

#print axioms Found.Pnp2656.len_bitsW
#print axioms Found.Pnp2656.lt2
#print axioms Found.Pnp2656.beqL_eq
#print axioms Found.Pnp2656.dv_lt
#print axioms Found.Pnp2656.md_eq
#print axioms Found.Pnp2656.bitsW_inj
#print axioms Found.Pnp2656.cnt_idx
#print axioms Found.Pnp2656.mem_idx
#print axioms Found.Pnp2656.cnt_none
#print axioms Found.Pnp2656.beqL_ne
#print axioms Found.Pnp2656.flat_idx
#print axioms Found.Pnp2656.len_idx
#print axioms Found.Pnp2656.d_idx
