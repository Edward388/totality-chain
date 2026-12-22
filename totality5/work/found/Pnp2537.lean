/-
  T330 piece 2537. found/Pnp2537 -- chain 6-7, RedPP step 5b: a fixed prefix template followed by a free witness.
  A list template F (each entry a constant or an input bit) gives the pattern patL F on positions below |F|; the
  positions |F| .. |F| + l - 1 are free. An assignment u that follows the pattern, truncated at |F| + l, is exactly
  the input asg (F filled with g ++ w) for the witness w read off u (suffix_iff); D is any property of inputs that
  respects pointwise equality (a circuit value). The verifier input enc x w = dbl x ++ [1, 1] ++ w is such a filled
  template followed by w: encF n doubles every input bit after a 0 and ends with two 1s (enc_fill).
    * patL, len_map', fill_at, patL_ge, patL_some, ltB_lt, tr_lt, suffix_iff, dblT, encF, map_app', dbl_fill,
      app_assoc', enc_fill.
  CIC dependence: none.
-/
import found.Pnp2533
import found.Pnp2535
import found.Pnp2454
namespace Found.Pnp2537
set_option autoImplicit false
open LibAccBinCnf (fillB)
open Found.Pnp191 (asg)
open Found.Pnp2519 (ltB ltB_t ltB_f)
open Found.Pnp2533 (Follows)
open Found.Pnp2535 (tr ltB_ge)

/-- The pattern of a list template. -/
def patL : List (Sum Bool Nat) -> Nat -> Option (Sum Bool Nat)
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: F, i + 1 => patL F i

theorem len_map' {A B : Type} (f : A -> B) : forall a : List A, (LibAccMcsp.mapB f a).length = a.length
  | [] => rfl
  | _ :: a => congrArg Nat.succ (len_map' f a)

theorem fill_at (g : Nat -> Bool) : forall (F : List (Sum Bool Nat)) (i : Nat) (s : Sum Bool Nat), patL F i = some s ->
    asg (LibAccMcsp.mapB (fillB g) F) i = fillB g s /\ i < F.length
  | [], _, _, h => by cases h
  | s0 :: _, 0, s, h => by
    have e : s0 = s := Option.some.inj h
    rw [← e]; exact ⟨rfl, Nat.zero_lt_succ _⟩
  | _ :: F, i + 1, s, h => by
    have q := fill_at g F i s h
    exact ⟨q.1, Nat.succ_lt_succ q.2⟩

theorem patL_some : forall (F : List (Sum Bool Nat)) (i : Nat), i < F.length -> Exists fun s => patL F i = some s
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | s :: _, 0, _ => ⟨s, rfl⟩
  | _ :: F, i + 1, h => patL_some F i (Nat.lt_of_succ_lt_succ h)

theorem ltB_lt (a b : Nat) (h : a < b) : ltB a b = true := by
  cases e : ltB a b with
  | true => rfl
  | false => exact absurd (ltB_f a b e) (Nat.not_le_of_lt h)

theorem tr_lt (N : Nat) (u : Nat -> Bool) (i : Nat) (h : i < N) : tr N u i = u i := by
  show cond (ltB i N) (u i) false = u i
  rw [ltB_lt i N h]; rfl

/-- **Following a prefix template with a free suffix is choosing a witness.** -/
theorem suffix_iff (g : Nat -> Bool) (F : List (Sum Bool Nat)) (l : Nat) (D : (Nat -> Bool) -> Prop)
    (hD : forall u u' : Nat -> Bool, (forall i, u i = u' i) -> D u -> D u') :
    (Exists fun u : Nat -> Bool => Follows g (patL F) (F.length + l) u /\ D (tr (F.length + l) u)) <->
    Exists fun w : List Bool => w.length = l /\ D (asg (LibAccMcsp.mapB (fillB g) F ++ w)) := by
  have hA : (LibAccMcsp.mapB (fillB g) F).length = F.length := len_map' _ F
  constructor
  · intro ⟨u, hf, hd⟩
    refine ⟨Found.Pnp2454.gen l (fun t => u (t + F.length)), Found.Pnp2454.len_gen l _, hD _ _ (fun i => ?_) hd⟩
    cases Nat.lt_or_ge i F.length with
    | inl hi =>
      have ⟨s, hs⟩ := patL_some F i hi
      rw [tr_lt _ u i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)), hf i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) s hs,
        Found.Pnp2436.asg_app_lt _ _ i (hA ▸ hi), (fill_at g F i s hs).1]
    | inr hi =>
      have ⟨t, ht⟩ := Nat.le.dest hi
      have e : i = t + (LibAccMcsp.mapB (fillB g) F).length := by rw [hA, Nat.add_comm]; exact ht.symm
      rw [e, Found.Pnp2436.asg_app_ge, hA]
      cases Nat.lt_or_ge t l with
      | inl htl =>
        rw [tr_lt _ u _ (by rw [Nat.add_comm]; exact Nat.add_lt_add_left htl _), Found.Pnp2454.asg_gen l _ t htl]
      | inr htl =>
        rw [Found.Pnp2454.asg_gen_ge l _ t htl]
        show cond (ltB (t + F.length) (F.length + l)) (u (t + F.length)) false = false
        rw [ltB_ge _ _ (by rw [Nat.add_comm]; exact Nat.add_le_add_right htl _)]; rfl
  · intro ⟨w, hw, hd⟩
    refine ⟨asg (LibAccMcsp.mapB (fillB g) F ++ w), fun i _ s hs => ?_, hD _ _ (fun i => ?_) hd⟩
    · have q := fill_at g F i s hs
      rw [Found.Pnp2436.asg_app_lt _ _ i (hA ▸ q.2), q.1]
    · cases Nat.lt_or_ge i (F.length + l) with
      | inl hi => exact (tr_lt _ _ i hi).symm
      | inr hi =>
        have hl : (LibAccMcsp.mapB (fillB g) F ++ w).length <= i := by
          rw [Found.Pnp650.len_app, hA, hw]; exact hi
        rw [Found.Pnp2436.asg_ge _ i hl]
        show false = cond (ltB i (F.length + l)) _ false
        rw [ltB_ge _ _ hi]; rfl

/-- The doubled input as a template: a 0 before every input bit. -/
def dblT : Nat -> Nat -> List (Sum Bool Nat)
  | _, 0 => []
  | k, n + 1 => Sum.inl false :: Sum.inr k :: dblT (k + 1) n

/-- The template of the verifier input prefix. -/
def encF (n : Nat) : List (Sum Bool Nat) := dblT 0 n ++ [Sum.inl true, Sum.inl true]

theorem map_app' {A B : Type} (f : A -> B) : forall a b : List A,
    LibAccMcsp.mapB f (a ++ b) = LibAccMcsp.mapB f a ++ LibAccMcsp.mapB f b
  | [], _ => rfl
  | x :: a, b => congrArg (f x :: ·) (map_app' f a b)

theorem dbl_fill (g : Nat -> Bool) : forall (x : List Bool) (k : Nat), (forall i, i < x.length -> g (k + i) = asg x i) ->
    LibAccMcsp.mapB (fillB g) (dblT k x.length) = Found.Pnp4.dbl x
  | [], _, _ => rfl
  | b :: x, k, h => by
    show false :: g k :: LibAccMcsp.mapB (fillB g) (dblT (k + 1) x.length) = false :: b :: Found.Pnp4.dbl x
    have h0 : g k = b := h 0 (Nat.zero_lt_succ _)
    rw [h0, dbl_fill g x (k + 1) (fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (Nat.succ_lt_succ hi))]

theorem app_assoc' : forall a b c : List Bool, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

/-- **The verifier input is the filled template followed by the witness.** -/
theorem enc_fill (x w : List Bool) :
    Found.Pnp4.enc x w = LibAccMcsp.mapB (fillB (asg x)) (encF x.length) ++ w := by
  show Found.Pnp4.dbl x ++ (true :: true :: w) = LibAccMcsp.mapB (fillB (asg x)) (dblT 0 x.length ++ [Sum.inl true, Sum.inl true]) ++ w
  rw [map_app', dbl_fill (asg x) x 0 (fun i _ => by rw [Nat.zero_add]), app_assoc']
  rfl

end Found.Pnp2537

#print axioms Found.Pnp2537.len_map'
#print axioms Found.Pnp2537.fill_at
#print axioms Found.Pnp2537.patL_some
#print axioms Found.Pnp2537.ltB_lt
#print axioms Found.Pnp2537.tr_lt
#print axioms Found.Pnp2537.suffix_iff
#print axioms Found.Pnp2537.map_app'
#print axioms Found.Pnp2537.dbl_fill
#print axioms Found.Pnp2537.app_assoc'
#print axioms Found.Pnp2537.enc_fill
