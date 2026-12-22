/-
  T330 piece 2621. found/Pnp2621 -- H67 path (i), piece K4b-0: a short list of points defeats every small circuit.
  allR n S lists every NAND gate list C of length at most S on n inputs, well formed, with an output wire o < n + |C|
  (mem_allR: exactly the GoodR n S circuits), and |allR n S| <= (S+1) ((n+S+1)^(2S) (n+S)) (len_allR). Plugged into
  Pnp2607.all_wrong with R = allR (n+1) s: if f has no circuit of the Lemma 23 size on pts and
  E^t (S+1)((n+1+s+1)^(2s)(n+1+s)) < (E+1)^t, then some list ys of at most t points of pts makes every circuit of
  size at most s wrong at a point of ys (no_agree). This is the counting half of OPS Lemma 17 (original checked).
    * memL_mem, mem_memL, len_app', len_mapL, len_rng, len_bindL, len_pairs, len_enumC, allR, mem_allR, pw_le,
      len_allR, ra_false, no_agree.
  CIC dependence: none.
-/
import found.Pnp2607
import found.Pnp2610
namespace Found.Pnp2621
set_option autoImplicit false
open Found.Pnp2512 (NG WFC MemL mapL bindL rng pairsL enumC mem_bind mem_map mem_rng mem_pairs enum_iff)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (rightAll all_wrong)

theorem memL_mem {A : Type} (a : A) : forall l : List A, MemL a l -> List.Mem a l
  | [], h => False.elim h
  | b :: l, h => by
    cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h2 => exact List.Mem.tail _ (memL_mem a l h2)

theorem mem_memL {A : Type} (a : A) : forall l : List A, List.Mem a l -> MemL a l
  | [], h => by cases h
  | b :: l, h => by
    cases h with
    | head => exact Or.inl rfl
    | tail _ h2 => exact Or.inr (mem_memL a l h2)

theorem len_app' {A : Type} : forall l m : List A, (l ++ m).length = l.length + m.length
  | [], m => by show m.length = 0 + m.length; rw [Nat.zero_add]
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app' l m, Nat.add_right_comm]

theorem len_mapL {A B : Type} (f : A -> B) : forall l : List A, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => by show (mapL f l).length + 1 = l.length + 1; rw [len_mapL f l]

theorem len_rng : forall k, (rng k).length = k
  | 0 => rfl
  | k + 1 => by show (rng k).length + 1 = k + 1; rw [len_rng k]

theorem len_bindL {A B : Type} (f : A -> List B) (M : Nat) : forall l : List A, (forall a, MemL a l -> (f a).length ≤ M) ->
    (bindL f l).length ≤ l.length * M
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    show (f a ++ bindL f l).length ≤ (l.length + 1) * M
    rw [len_app', Nat.succ_mul, Nat.add_comm (l.length * M)]
    exact Nat.add_le_add (h a (Or.inl rfl)) (len_bindL f M l (fun b hb => h b (Or.inr hb)))

theorem len_pairs (m : Nat) : (pairsL m).length ≤ m * m := by
  unfold pairsL
  have h := len_bindL (fun i => mapL (fun j => ((i, j) : NG)) (rng m)) m (rng m) (fun a _ => by
    rw [len_mapL, len_rng]; exact Nat.le_refl m)
  rw [len_rng] at h; exact h

theorem len_enumC (n : Nat) : forall s k, (enumC n s k).length ≤ (n + k + s) ^ (2 * s)
  | 0, _ => Nat.le_refl 1
  | s + 1, k => by
    show (bindL (fun g => mapL (fun C => g :: C) (enumC n s (k + 1))) (pairsL (n + k))).length ≤ _
    have h1 := len_bindL (fun g => mapL (fun C => g :: C) (enumC n s (k + 1))) ((n + k + (s + 1)) ^ (2 * s))
      (pairsL (n + k)) (fun g _ => by
        rw [len_mapL]
        have e : n + (k + 1) + s = n + k + (s + 1) := by lib_nat
        have h2 := len_enumC n s (k + 1)
        rw [e] at h2; exact h2)
    refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ (len_pairs (n + k))) ?_)
    have hb : n + k ≤ n + k + (s + 1) := Nat.le_add_right _ _
    have e2 : (n + k + (s + 1)) ^ (2 * (s + 1)) = (n + k + (s + 1)) * (n + k + (s + 1)) * (n + k + (s + 1)) ^ (2 * s) := by
      have e3 : 2 * (s + 1) = 2 * s + 1 + 1 := rfl
      rw [e3, Nat.pow_succ, Nat.pow_succ]; lib_nat
    rw [e2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hb)

/-- All small well-formed circuits with an output wire. -/
def allR (n S : Nat) : List (Prod (List NG) Nat) :=
  bindL (fun s => bindL (fun C => mapL (fun o => (C, o)) (rng (n + s))) (enumC n s 0)) (rng (S + 1))

theorem mem_allR (n S : Nat) (V : Prod (List NG) Nat) : MemL V (allR n S) <-> GoodR n S V := by
  constructor
  · intro h
    obtain ⟨s, hs, h2⟩ := (mem_bind _ _ V).mp h
    obtain ⟨C, hC, h3⟩ := (mem_bind _ _ V).mp h2
    obtain ⟨o, ho, e⟩ := (mem_map _ _ V).mp h3
    obtain ⟨hl, hw⟩ := (enum_iff n s 0 C).mp hC
    rw [e]
    refine ⟨hw, ?_, ?_⟩
    · show o < n + C.length; rw [hl]; exact (mem_rng _ o).mp ho
    · show C.length ≤ S; rw [hl]; exact Nat.le_of_lt_succ ((mem_rng _ s).mp hs)
  · intro ⟨hw, ho, hs⟩
    refine (mem_bind _ _ V).mpr ⟨V.1.length, (mem_rng _ _).mpr (Nat.lt_succ_of_le hs), ?_⟩
    refine (mem_bind _ _ V).mpr ⟨V.1, (enum_iff n _ 0 V.1).mpr ⟨rfl, hw⟩, ?_⟩
    exact (mem_map _ _ V).mpr ⟨V.2, (mem_rng _ _).mpr ho, rfl⟩

theorem pw_le (b e : Nat) (b' e' : Nat) (hb : b ≤ b') (hb1 : 1 ≤ b') (he : e ≤ e') : b ^ e ≤ b' ^ e' :=
  Nat.le_trans (Found.Pnp2592.pow_le_base hb e) (Found.Pnp2610.pow_mono b' hb1 e e' he)

theorem len_allR (n S : Nat) : (allR n S).length ≤ (S + 1) * ((n + S + 1) ^ (2 * S) * (n + S)) := by
  have h := len_bindL (fun s => bindL (fun C => mapL (fun o => ((C, o) : Prod (List NG) Nat)) (rng (n + s))) (enumC n s 0))
    ((n + S + 1) ^ (2 * S) * (n + S)) (rng (S + 1)) (fun s hs => by
      have hsS : s ≤ S := Nat.le_of_lt_succ ((mem_rng _ s).mp hs)
      have h2 := len_bindL (fun C => mapL (fun o => ((C, o) : Prod (List NG) Nat)) (rng (n + s))) (n + S) (enumC n s 0)
        (fun C _ => by rw [len_mapL, len_rng]; exact Nat.add_le_add_left hsS n)
      refine Nat.le_trans h2 (Nat.mul_le_mul_right _ ?_)
      refine Nat.le_trans (len_enumC n s 0) (pw_le _ _ _ _ ?_ (Nat.le_add_left 1 _) (Nat.mul_le_mul_left 2 hsS))
      show n + 0 + s ≤ n + S + 1
      rw [Nat.add_zero]; exact Nat.le_trans (Nat.add_le_add_left hsS n) (Nat.le_succ _))
  rw [len_rng] at h; exact h

theorem ra_false (f : List Bool -> Bool) (V : Prod (List NG) Nat) : forall ys : List (List Bool),
    rightAll f ys V = false -> Exists fun y => List.Mem y ys /\ votes y V ≠ f y
  | [], h => by cases h
  | y :: ys, h => by
    have h' : (!(xor (votes y V) (f y)) && rightAll f ys V) = false := h
    cases e : xor (votes y V) (f y) with
    | true =>
      refine ⟨y, List.Mem.head _, fun q => ?_⟩
      rw [q] at e
      have hs : xor (f y) (f y) = false := by cases f y <;> rfl
      rw [hs] at e; cases e
    | false =>
      rw [e] at h'
      obtain ⟨z, hz, hv⟩ := ra_false f V ys h'
      exact ⟨z, List.Mem.tail _ hz, hv⟩

/-- **A short list of points makes every circuit of size at most s wrong somewhere.** -/
theorem no_agree (n s k h E t : Nat) (f : List Bool -> Bool) (pts : List (List Bool))
    (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ Found.Pnp679.rdW (Found.Pnp2512.runN y C) o ≠ f y)
    (ht : E ^ t * ((s + 1) * ((n + 1 + s + 1) ^ (2 * s) * (n + 1 + s))) < (E + 1) ^ t) :
    Exists fun ys : List (List Bool) => ys.length ≤ t /\ (forall y, List.Mem y ys -> List.Mem y pts) /\
      forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y ys /\ votes y V ≠ f y := by
  obtain ⟨ys, hl, hm, hw⟩ := all_wrong n s k h E t (allR (n + 1) s)
    (fun V hV => (mem_allR (n + 1) s V).mp (mem_memL V _ hV)) f pts hpts hkh hN hno
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (len_allR (n + 1) s)) ht)
  exact ⟨ys, hl, hm, fun V hV => ra_false f V ys (hw V (memL_mem V _ ((mem_allR (n + 1) s V).mpr hV)))⟩

end Found.Pnp2621

#print axioms Found.Pnp2621.memL_mem
#print axioms Found.Pnp2621.mem_memL
#print axioms Found.Pnp2621.len_app'
#print axioms Found.Pnp2621.len_mapL
#print axioms Found.Pnp2621.len_rng
#print axioms Found.Pnp2621.len_bindL
#print axioms Found.Pnp2621.len_pairs
#print axioms Found.Pnp2621.len_enumC
#print axioms Found.Pnp2621.mem_allR
#print axioms Found.Pnp2621.pw_le
#print axioms Found.Pnp2621.len_allR
#print axioms Found.Pnp2621.ra_false
#print axioms Found.Pnp2621.no_agree
