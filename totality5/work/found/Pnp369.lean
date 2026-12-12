/-
  T330 piece 369. found/Pnp369 -- all restriction vectors with k stars (route W, algorithmic side:
  thirty-second piece toward satisfiability of bounded-depth circuits).

  VK n k lists the vectors of length n over {none, some false, some true} with exactly k entries
  none: a vector starts with none (and has k - 1 more stars) or with a value (and k more). Its
  length is cR n k (cR (n+1) (k+1) = cR n k + 2 cR n (k+1), cR (n+1) 0 = 2 cR n 0, so
  cR n k = C(n, k) 2^(n-k)). Every vector of length n with k stars is in VK n k (vk_complete),
  every member has length n and k stars (vk_sound), and VK n k has no repetitions for the lawful
  test eqL eqOB (vk_nodup).
    * eqOB, eqOB_eq, eqOB_refl;
    * mem_map_inv, nodup_app, nodup_map_cons;
    * VK, cR, len_vk, vk_cons_some, vk_complete, vk_sound, vk_nodup.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp368

namespace Found.Pnp369

open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv)
open Found.Pnp366 (stars)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl len_app len_map mem_map')
open Found.Pnp115 (mem_cons_cases)

/-- Equality test on Option Bool. -/
def eqOB : Option Bool -> Option Bool -> Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some false, some false => true
  | some false, some true => false
  | some true, some false => false
  | some true, some true => true

theorem eqOB_eq : forall a b : Option Bool, eqOB a b = true -> a = b
  | none, none, _ => rfl
  | none, some _, h => nomatch h
  | some _, none, h => nomatch h
  | some false, some false, _ => rfl
  | some false, some true, h => nomatch h
  | some true, some false, h => nomatch h
  | some true, some true, _ => rfl

theorem eqOB_refl : forall a : Option Bool, eqOB a a = true
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem mem_map_inv {α β : Type} (f : α -> β) : forall (l : List α) (y : β), y ∈ l.map f ->
    Exists fun x : α => x ∈ l /\ y = f x
  | [], _, h => nomatch h
  | x :: l, y, h => by
    cases mem_cons_cases h with
    | inl e => exact ⟨x, List.Mem.head l, e⟩
    | inr h' =>
      obtain ⟨z, hz, ez⟩ := mem_map_inv f l y h'
      exact ⟨z, List.Mem.tail x hz, ez⟩

theorem nodup_app {α : Type} (eq : α -> α -> Bool) : forall (l1 l2 : List α), NodupB eq l1 ->
    NodupB eq l2 -> (forall a b, a ∈ l1 -> b ∈ l2 -> eq b a = false) -> NodupB eq (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, h1, h2, hc => by
    have h1' : (forall b, b ∈ l1 -> eq b a = false) /\ NodupB eq l1 := h1
    refine And.intro (fun b hb => ?_) (nodup_app eq l1 l2 h1'.2 h2
      (fun x y hx hy => hc x y (List.Mem.tail a hx) hy))
    cases mem_app_inv l1 l2 hb with
    | inl hb1 => exact h1'.1 b hb1
    | inr hb2 => exact hc a b (List.Mem.head l1) hb2

theorem nodup_map_cons (c : Option Bool) : forall A : List (List (Option Bool)),
    NodupB (eqL eqOB) A -> NodupB (eqL eqOB) (A.map (List.cons c))
  | [], _ => True.intro
  | a :: A, h => by
    have h' : (forall b, b ∈ A -> eqL eqOB b a = false) /\ NodupB (eqL eqOB) A := h
    refine And.intro (fun b hb => ?_) (nodup_map_cons c A h'.2)
    obtain ⟨b', hb', eb⟩ := mem_map_inv (List.cons c) A b hb
    rw [eb]
    show (eqOB c c && eqL eqOB b' a) = false
    rw [eqOB_refl c, h'.1 b' hb']
    rfl

/-- Two lists of vectors with different first entries share no element. -/
theorem cross (x y : Option Bool) (hxy : eqOB y x = false) (A B : List (List (Option Bool))) :
    forall a b, a ∈ A.map (List.cons x) -> b ∈ B.map (List.cons y) -> eqL eqOB b a = false := by
  intro a b ha hb
  obtain ⟨a', _, ea⟩ := mem_map_inv (List.cons x) A a ha
  obtain ⟨b', _, eb⟩ := mem_map_inv (List.cons y) B b hb
  rw [ea, eb]
  show (eqOB y x && eqL eqOB b' a') = false
  rw [hxy]
  rfl

/-- The vectors of length n with k stars. -/
def VK : Nat -> Nat -> List (List (Option Bool))
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (VK n 0).map (List.cons (some false)) ++ (VK n 0).map (List.cons (some true))
  | n + 1, k + 1 => (VK n k).map (List.cons none) ++
      ((VK n (k + 1)).map (List.cons (some false)) ++ (VK n (k + 1)).map (List.cons (some true)))

/-- Their number: C(n, k) 2^(n-k). -/
def cR : Nat -> Nat -> Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => cR n 0 + cR n 0
  | n + 1, k + 1 => cR n k + (cR n (k + 1) + cR n (k + 1))

theorem len_vk : forall n k : Nat, (VK n k).length = cR n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    show ((VK n 0).map (List.cons (some false)) ++ (VK n 0).map (List.cons (some true))).length =
      cR n 0 + cR n 0
    rw [len_app, len_map, len_map, len_vk n 0]
  | n + 1, k + 1 => by
    show ((VK n k).map (List.cons none) ++
      ((VK n (k + 1)).map (List.cons (some false)) ++ (VK n (k + 1)).map (List.cons (some true)))).length
      = cR n k + (cR n (k + 1) + cR n (k + 1))
    rw [len_app, len_app, len_map, len_map, len_map, len_vk n k, len_vk n (k + 1)]

theorem vk_cons_some (n k : Nat) (b : Bool) (w : List (Option Bool)) (hw : w ∈ VK n k) :
    some b :: w ∈ VK (n + 1) k := by
  cases k with
  | zero =>
    cases b with
    | false => exact mem_app_l _ _ (mem_map' (List.cons (some false)) _ w hw)
    | true => exact mem_app_r _ _ (mem_map' (List.cons (some true)) _ w hw)
  | succ k =>
    cases b with
    | false => exact mem_app_r _ _ (mem_app_l _ _ (mem_map' (List.cons (some false)) _ w hw))
    | true => exact mem_app_r _ _ (mem_app_r _ _ (mem_map' (List.cons (some true)) _ w hw))

/-- Every vector is in the list for its length and its number of stars. -/
theorem vk_complete : forall v : List (Option Bool), v ∈ VK v.length (stars v)
  | [] => List.Mem.head _
  | none :: v => mem_app_l _ _ (mem_map' (List.cons none) _ v (vk_complete v))
  | some b :: v => vk_cons_some v.length (stars v) b v (vk_complete v)

/-- Every member has length n and k stars. -/
theorem vk_sound : forall (n k : Nat) (w : List (Option Bool)), w ∈ VK n k ->
    w.length = n /\ stars w = k
  | 0, 0, w, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact And.intro rfl rfl
    | inr h' => exact nomatch h'
  | 0, _ + 1, _, h => nomatch h
  | n + 1, 0, w, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨w', hw', e⟩ := mem_map_inv _ _ w h1
      have ih := vk_sound n 0 w' hw'
      rw [e]; exact And.intro (congrArg Nat.succ ih.1) ih.2
    | inr h2 =>
      obtain ⟨w', hw', e⟩ := mem_map_inv _ _ w h2
      have ih := vk_sound n 0 w' hw'
      rw [e]; exact And.intro (congrArg Nat.succ ih.1) ih.2
  | n + 1, k + 1, w, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨w', hw', e⟩ := mem_map_inv _ _ w h1
      have ih := vk_sound n k w' hw'
      rw [e]; exact And.intro (congrArg Nat.succ ih.1) (congrArg Nat.succ ih.2)
    | inr h2 =>
      cases mem_app_inv _ _ h2 with
      | inl h3 =>
        obtain ⟨w', hw', e⟩ := mem_map_inv _ _ w h3
        have ih := vk_sound n (k + 1) w' hw'
        rw [e]; exact And.intro (congrArg Nat.succ ih.1) ih.2
      | inr h4 =>
        obtain ⟨w', hw', e⟩ := mem_map_inv _ _ w h4
        have ih := vk_sound n (k + 1) w' hw'
        rw [e]; exact And.intro (congrArg Nat.succ ih.1) ih.2

/-- No vector is listed twice. -/
theorem vk_nodup : forall n k : Nat, NodupB (eqL eqOB) (VK n k)
  | 0, 0 => And.intro (fun _ h => nomatch h) True.intro
  | 0, _ + 1 => True.intro
  | n + 1, 0 =>
    nodup_app _ _ _ (nodup_map_cons _ _ (vk_nodup n 0)) (nodup_map_cons _ _ (vk_nodup n 0))
      (cross (some false) (some true) rfl _ _)
  | n + 1, k + 1 => by
    refine nodup_app _ _ _ (nodup_map_cons _ _ (vk_nodup n k))
      (nodup_app _ _ _ (nodup_map_cons _ _ (vk_nodup n (k + 1)))
        (nodup_map_cons _ _ (vk_nodup n (k + 1))) (cross (some false) (some true) rfl _ _))
      (fun a b ha hb => ?_)
    cases mem_app_inv _ _ hb with
    | inl h1 => exact cross none (some false) rfl _ _ a b ha h1
    | inr h2 => exact cross none (some true) rfl _ _ a b ha h2

end Found.Pnp369

#print axioms Found.Pnp369.eqOB_eq
#print axioms Found.Pnp369.eqOB_refl
#print axioms Found.Pnp369.mem_map_inv
#print axioms Found.Pnp369.nodup_app
#print axioms Found.Pnp369.nodup_map_cons
#print axioms Found.Pnp369.cross
#print axioms Found.Pnp369.len_vk
#print axioms Found.Pnp369.vk_cons_some
#print axioms Found.Pnp369.vk_complete
#print axioms Found.Pnp369.vk_sound
#print axioms Found.Pnp369.vk_nodup
