/-
  T330 piece 780. found/Pnp780 -- the first missed table described by quantifiers (route (a)-3:
  the logical form behind placing Kannan's language in the third level).

  The input x sits at position idxB x of Pnp8.allBits |x|, and the entry at position i has index i
  (nth_allBits, idx_nth); so idxB is injective on strings of one length (idx_inj). Pnp17.findMiss
  returns an entry all of whose predecessors are members (findMiss_pos). Hence, when the count
  allows, hardTab m L = p iff p has length pow2 m, is missed, and every q of that length with a
  smaller index is hit (hard_char): one existential, then universals over tables, with membership
  in the decoded list meaning that some description of length at most L decodes to q (hit_iff).
    * nthL; nthL_app_l, nthL_app_r, nthL_mapC, nthL_ge, nth_allBits, InL_of_nth, idx_nth, idx_inj, findMiss_pos,
      memL_map_inv, allLe_len, hit_iff, hard_char.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp775
import found.Pnp765

namespace Found.Pnp780

open Found.Pnp8 (allBits mapC InL allBits_len InL_app_inv InL_mapC_inv)
open Found.Pnp9 (pow2 length_allBits length_mapC)
open Found.Pnp17 (memL findMiss pickO eqL eqL_eq mem_of_InL)
open Found.Pnp760 (tabD)
open Found.Pnp763 (allLe len_app' mem_allLe InL_map)
open Found.Pnp775 (idxB idx_lt hardTab hardTab_spec)

def nthL : List (List Bool) -> Nat -> Option (List Bool)
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: A, i + 1 => nthL A i

theorem nthL_app_l : forall (A B : List (List Bool)) (i : Nat), i < A.length -> nthL (A ++ B) i = nthL A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthL_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nthL_app_r : forall (A B : List (List Bool)) (i : Nat), nthL (A ++ B) (A.length + i) = nthL B i
  | [], B, i => by show nthL B (0 + i) = nthL B i; rw [Nat.zero_add]
  | a :: A, B, i => by
    show nthL (a :: (A ++ B)) (A.length + 1 + i) = nthL B i
    rw [Nat.add_right_comm]
    exact nthL_app_r A B i

theorem nthL_mapC (b : Bool) : forall (A : List (List Bool)) (i : Nat),
    nthL (mapC b A) i = match nthL A i with | none => none | some w => some (b :: w)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: A, i + 1 => nthL_mapC b A i

theorem nthL_ge : forall (A : List (List Bool)) (i : Nat), A.length <= i -> nthL A i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: A, i + 1, h => nthL_ge A i (Nat.le_of_succ_le_succ h)

/-- x sits at position idxB x. -/
theorem nth_allBits : forall x : List Bool, nthL (allBits x.length) (idxB x) = some x
  | [] => rfl
  | false :: x => by
    show nthL (mapC false (allBits x.length) ++ mapC true (allBits x.length)) (idxB x) = some (false :: x)
    rw [nthL_app_l _ _ _ (by rw [length_mapC, length_allBits]; exact idx_lt x), nthL_mapC, nth_allBits x]
  | true :: x => by
    show nthL (mapC false (allBits x.length) ++ mapC true (allBits x.length)) (pow2 x.length + idxB x) =
      some (true :: x)
    have e : pow2 x.length = (mapC false (allBits x.length)).length := by rw [length_mapC, length_allBits]
    rw [e, nthL_app_r, nthL_mapC, nth_allBits x]

theorem InL_of_nth : forall (A : List (List Bool)) (k : Nat) (u : List Bool), nthL A k = some u -> InL u A
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => Or.inl (Option.some.inj h).symm
  | _ :: A, k + 1, u, h => Or.inr (InL_of_nth A k u h)

/-- The entry at position i has index i. -/
theorem idx_nth : forall (n i : Nat) (w : List Bool), nthL (allBits n) i = some w -> idxB w = i
  | 0, 0, w, h => by
    have e : [] = w := Option.some.inj h
    rw [<- e]; rfl
  | 0, _ + 1, w, h => by
    have h0 : (none : Option (List Bool)) = some w := h
    cases h0
  | n + 1, i, w, h => by
    have hA : (mapC false (allBits n)).length = pow2 n := by rw [length_mapC, length_allBits]
    have h' : nthL (mapC false (allBits n) ++ mapC true (allBits n)) i = some w := h
    cases Nat.lt_or_ge i (pow2 n) with
    | inl hl =>
      rw [nthL_app_l _ _ _ (by rw [hA]; exact hl), nthL_mapC] at h'
      cases e : nthL (allBits n) i with
      | none =>
        rw [e] at h'
        have h0 : (none : Option (List Bool)) = some w := h'
        cases h0
      | some u =>
        rw [e] at h'
        have ew : false :: u = w := Option.some.inj h'
        rw [<- ew]
        exact idx_nth n i u e
    | inr hg =>
      obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (pow2 n) i hg
      rw [hk, <- hA, nthL_app_r, nthL_mapC] at h'
      cases e : nthL (allBits n) k with
      | none =>
        rw [e] at h'
        have h0 : (none : Option (List Bool)) = some w := h'
        cases h0
      | some u =>
        rw [e] at h'
        have ew : true :: u = w := Option.some.inj h'
        rw [<- ew, hk]
        have hu : u.length = n := allBits_len n u (InL_of_nth (allBits n) k u e)
        show pow2 u.length + idxB u = pow2 n + k
        rw [hu, idx_nth n k u e]

theorem idx_inj (x y : List Bool) (hl : x.length = y.length) (h : idxB x = idxB y) : x = y := by
  have a := nth_allBits x
  have b := nth_allBits y
  rw [hl, h, b] at a
  exact (Option.some.inj a).symm

/-- findMiss returns an entry all of whose predecessors are members. -/
theorem findMiss_pos (A : List (List Bool)) : forall (L : List (List Bool)) (p : List Bool),
    findMiss A L = some p -> Exists fun i => nthL L i = some p /\
      forall j q, j < i -> nthL L j = some q -> memL q A = true
  | [], _, h => by cases h
  | a :: L, p, h => by
    have h' : pickO (memL a A) (findMiss A L) (some a) = some p := h
    cases ha : memL a A with
    | false =>
      rw [ha] at h'
      exact ⟨0, h', fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
    | true =>
      rw [ha] at h'
      obtain ⟨i, hi, hb⟩ := findMiss_pos A L p h'
      refine ⟨i + 1, hi, fun j q hj hq => ?_⟩
      cases j with
      | zero =>
        have e : a = q := Option.some.inj hq
        rw [<- e]; exact ha
      | succ j => exact hb j q (Nat.lt_of_succ_lt_succ hj) hq

theorem memL_map_inv (f : List Bool -> List Bool) (q : List Bool) : forall B : List (List Bool),
    memL q (B.map f) = true -> Exists fun d => InL d B /\ f d = q
  | [], h => Bool.noConfusion h
  | d :: B, h => by
    cases e : eqL q (f d) with
    | true => exact ⟨d, Or.inl rfl, (eqL_eq q (f d) e).symm⟩
    | false =>
      have h' : (eqL q (f d) || memL q (B.map f)) = true := h
      rw [e] at h'
      obtain ⟨d', hd', hf⟩ := memL_map_inv f q B h'
      exact ⟨d', Or.inr hd', hf⟩

theorem allLe_len (d : List Bool) : forall L : Nat, InL d (allLe L) -> d.length <= L
  | 0, h => Nat.le_of_eq (allBits_len 0 d h)
  | L + 1, h => by
    cases InL_app_inv d _ (allLe L) h with
    | inl h1 => exact Nat.le_succ_of_le (allLe_len d L h1)
    | inr h2 => exact Nat.le_of_eq (allBits_len (L + 1) d h2)

/-- Being hit means some description of length at most L decodes to it. -/
theorem hit_iff (m L : Nat) (q : List Bool) :
    memL q ((allLe L).map (tabD (fun _ => m) [])) = true <->
      Exists fun d : List Bool => d.length <= L /\ tabD (fun _ => m) [] d = q :=
  Iff.intro
    (fun h => match memL_map_inv _ q _ h with | ⟨d, hd, hf⟩ => ⟨d, allLe_len d L hd, hf⟩)
    (fun h => match h with
      | ⟨d, hd, hf⟩ => by
        have hin := InL_map (tabD (fun _ => m) []) d _ (mem_allLe d L hd)
        rw [hf] at hin
        exact mem_of_InL q _ hin)

/-- The first missed table, by quantifiers. -/
theorem hard_char (m L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 m)) (p : List Bool) :
    hardTab m L = p <->
      (p.length = pow2 m /\ memL p ((allLe L).map (tabD (fun _ => m) [])) = false /\
        forall q : List Bool, q.length = pow2 m -> idxB q < idxB p ->
          memL q ((allLe L).map (tabD (fun _ => m) [])) = true) := by
  have sp := hardTab_spec m L h
  -- the position of hardTab
  have pos : forall q : List Bool, q.length = pow2 m -> idxB q < idxB (hardTab m L) ->
      memL q ((allLe L).map (tabD (fun _ => m) [])) = true := by
    intro q hq hlt
    unfold hardTab at hlt
    cases hf : findMiss ((allLe L).map (tabD (fun _ => m) [])) (allBits (pow2 m)) with
    | none =>
      rw [hf] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | some p0 =>
      rw [hf] at hlt
      obtain ⟨i, hi, hb⟩ := findMiss_pos _ _ p0 hf
      have ei : idxB p0 = i := idx_nth (pow2 m) i p0 hi
      have nq : nthL (allBits (pow2 m)) (idxB q) = some q := by
        have t := nth_allBits q
        rw [hq] at t
        exact t
      exact hb (idxB q) q (by rw [<- ei]; exact hlt) nq
  refine Iff.intro (fun e => ?_) (fun hp => ?_)
  · rw [<- e]
    exact ⟨sp.1, sp.2, pos⟩
  · obtain ⟨hl, hm, hb⟩ := hp
    cases Nat.lt_or_ge (idxB p) (idxB (hardTab m L)) with
    | inl hlt =>
      rw [pos p hl hlt] at hm
      exact Bool.noConfusion hm
    | inr hge =>
      cases Nat.lt_or_ge (idxB (hardTab m L)) (idxB p) with
      | inl hlt =>
        have t := hb (hardTab m L) sp.1 hlt
        rw [sp.2] at t
        exact Bool.noConfusion t
      | inr hge2 =>
        exact idx_inj _ _ (sp.1.trans hl.symm) (Nat.le_antisymm hge hge2)

end Found.Pnp780

#print axioms Found.Pnp780.nthL_app_l
#print axioms Found.Pnp780.nthL_app_r
#print axioms Found.Pnp780.nthL_mapC
#print axioms Found.Pnp780.nthL_ge
#print axioms Found.Pnp780.nth_allBits
#print axioms Found.Pnp780.InL_of_nth
#print axioms Found.Pnp780.idx_nth
#print axioms Found.Pnp780.idx_inj
#print axioms Found.Pnp780.findMiss_pos
#print axioms Found.Pnp780.memL_map_inv
#print axioms Found.Pnp780.allLe_len
#print axioms Found.Pnp780.hit_iff
#print axioms Found.Pnp780.hard_char
