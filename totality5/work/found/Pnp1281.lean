/-
  T330 piece 1281. found/Pnp1281 -- the cone list of a block (route (a)-2, step (viii), part (b),
  PNP_MAP note 91 progress 35: coneF runs down the blocks j, j - 1, ..., 0 and puts a block in front
  of the list when it is j or it is off J and a predecessor of a listed block off J (incl, anyPr).
  The cone list C j = coneF [] (rng (j + 1)) holds exactly the needed blocks of Pnp1280: every listed
  block is needed (cone_need) and every needed block is listed (need_cone), using the split of the
  block range at u (rng_split) and that later blocks only add later-processed members (cone_sub)).

  anyPr, incl, coneF, coneL; anyPr_true, anyPr_of, cone_mono, cone_sub, cone_need, cone_app,
  mem_rng_lt, rng_split, need_le, need_cone.
    * coneF, coneL; cone_need, need_cone.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1280

namespace Found.Pnp1281

open Found.Pnp1223 (memB memB_of memB_true rng)
open Found.Pnp1279 (beq_self)
open Found.Pnp1280 (Need)

/-- Some listed block off J has u as a predecessor. -/
def anyPr (pr : Nat -> List Nat) (J : Nat -> Bool) (u : Nat) : List Nat -> Bool
  | [] => false
  | v :: l => (!(J v) && memB u (pr v)) || anyPr pr J u l

def incl (pr : Nat -> List Nat) (J : Nat -> Bool) (j u : Nat) (acc : List Nat) : Bool :=
  Nat.beq u j || (!(J u) && anyPr pr J u acc)

/-- Run down the candidates, putting included blocks in front. -/
def coneF (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat -> List Nat -> List Nat
  | acc, [] => acc
  | acc, u :: us => coneF pr J j (match incl pr J j u acc with | true => u :: acc | false => acc) us

/-- The cone list of block j. -/
def coneL (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat := coneF pr J j [] (rng (j + 1))

theorem anyPr_true (pr : Nat -> List Nat) (J : Nat -> Bool) (u : Nat) : forall l : List Nat, anyPr pr J u l = true ->
    Exists fun v => v ∈ l /\ J v = false /\ u ∈ pr v
  | [], h => Bool.noConfusion h
  | v :: l, h => by
    have h0 : ((!(J v)) && memB u (pr v) || anyPr pr J u l) = true := h
    cases hJ : J v with
    | true =>
      rw [hJ] at h0
      obtain ⟨w, hw, k⟩ := anyPr_true pr J u l h0
      exact ⟨w, List.Mem.tail _ hw, k⟩
    | false =>
      cases hm : memB u (pr v) with
      | true => exact ⟨v, List.Mem.head _, hJ, memB_true u (pr v) hm⟩
      | false =>
        rw [hJ, hm] at h0
        obtain ⟨w, hw, k⟩ := anyPr_true pr J u l h0
        exact ⟨w, List.Mem.tail _ hw, k⟩

theorem anyPr_of (pr : Nat -> List Nat) (J : Nat -> Bool) (u v : Nat) (hJ : J v = false) (hu : u ∈ pr v) :
    forall l : List Nat, v ∈ l -> anyPr pr J u l = true
  | [], h => nomatch h
  | w :: l, h => by
    show ((!(J w)) && memB u (pr w) || anyPr pr J u l) = true
    cases h with
    | head => rw [hJ, memB_of u (pr v) hu]; rfl
    | tail _ h' => rw [anyPr_of pr J u v hJ hu l h']; cases ((!(J w)) && memB u (pr w)) <;> rfl

theorem cone_mono (pr : Nat -> List Nat) (J : Nat -> Bool) (j x : Nat) :
    forall (us acc : List Nat), x ∈ acc -> x ∈ coneF pr J j acc us
  | [], _, h => h
  | u :: us, acc, h => by
    show x ∈ coneF pr J j (match incl pr J j u acc with | true => u :: acc | false => acc) us
    cases incl pr J j u acc with
    | true => exact cone_mono pr J j x us (u :: acc) (List.Mem.tail _ h)
    | false => exact cone_mono pr J j x us acc h

theorem cone_sub (pr : Nat -> List Nat) (J : Nat -> Bool) (j x : Nat) :
    forall (us acc : List Nat), x ∈ coneF pr J j acc us -> x ∈ acc \/ x ∈ us
  | [], _, h => Or.inl h
  | u :: us, acc, h => by
    have h' : x ∈ coneF pr J j (match incl pr J j u acc with | true => u :: acc | false => acc) us := h
    cases hi : incl pr J j u acc with
    | true =>
      rw [hi] at h'
      cases cone_sub pr J j x us (u :: acc) h' with
      | inl q =>
        cases q with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ q' => exact Or.inl q'
      | inr q => exact Or.inr (List.Mem.tail _ q)
    | false =>
      rw [hi] at h'
      cases cone_sub pr J j x us acc h' with
      | inl q => exact Or.inl q
      | inr q => exact Or.inr (List.Mem.tail _ q)

theorem cone_need (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (us acc : List Nat), (forall x, x ∈ acc -> Need pr J j x) -> forall x, x ∈ coneF pr J j acc us -> Need pr J j x
  | [], _, h, x, hx => h x hx
  | u :: us, acc, h, x, hx => by
    have hx' : x ∈ coneF pr J j (match incl pr J j u acc with | true => u :: acc | false => acc) us := hx
    cases hi : incl pr J j u acc with
    | true =>
      rw [hi] at hx'
      refine cone_need pr J j us (u :: acc) (fun y hy => ?_) x hx'
      cases hy with
      | head =>
        cases hb : Nat.beq u j with
        | true => rw [Found.Pnp1279.eq_of_beq u j hb]; exact Need.root
        | false =>
          have h2 : (false || (!(J u) && anyPr pr J u acc)) = true := by rw [<- hb]; exact hi
          cases hJ : J u with
          | true => rw [hJ] at h2; exact Bool.noConfusion h2
          | false =>
            rw [hJ] at h2
            obtain ⟨v, hv, hJv, hu⟩ := anyPr_true pr J u acc h2
            exact Need.step v u (h v hv) hJv hu hJ
      | tail _ hy' => exact h y hy'
    | false =>
      rw [hi] at hx'
      exact cone_need pr J j us acc h x hx'

theorem cone_app (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (A B acc : List Nat), coneF pr J j acc (A ++ B) = coneF pr J j (coneF pr J j acc A) B
  | [], _, _ => rfl
  | _ :: A, B, _ => cone_app pr J j A B _

theorem mem_rng_lt (x : Nat) : forall n, x ∈ rng n -> x < n
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ h' => exact Nat.lt_succ_of_lt (mem_rng_lt x n h')

theorem rng_split (u : Nat) : forall j, u <= j -> Exists fun A : List Nat =>
    rng (j + 1) = A ++ (u :: rng u) /\ (forall x, x ∈ A -> u < x)
  | 0, h => by
    have e : u = 0 := Nat.le_antisymm h (Nat.zero_le u)
    rw [e]; exact ⟨[], rfl, fun _ hx => nomatch hx⟩
  | j + 1, h => by
    cases Nat.lt_or_ge u (j + 1) with
    | inl hl =>
      obtain ⟨A, eA, hA⟩ := rng_split u j (Nat.le_of_lt_succ hl)
      refine ⟨(j + 1) :: A, ?_, fun x hx => ?_⟩
      · show (j + 1) :: rng (j + 1) = (j + 1) :: (A ++ (u :: rng u))
        rw [eA]
      · cases hx with
        | head => exact hl
        | tail _ hx' => exact hA x hx'
    | inr hg =>
      have e : u = j + 1 := Nat.le_antisymm h hg
      rw [e]; exact ⟨[], rfl, fun _ hx => nomatch hx⟩

theorem need_le (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (u : Nat) (h : Need pr J j u) : u <= j := by
  induction h with
  | root => exact Nat.le_refl j
  | step i u _ _ hu _ ih => exact Nat.le_trans (Nat.le_of_lt (hpr i u hu)) ih

/-- Every needed block is in the cone list. -/
theorem need_cone (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (u : Nat) (h : Need pr J j u) : u ∈ coneL pr J j := by
  induction h with
  | root =>
    show j ∈ coneF pr J j (match incl pr J j j [] with | true => j :: [] | false => []) (rng j)
    have e : incl pr J j j [] = true := by
      show (Nat.beq j j || (!(J j) && anyPr pr J j [])) = true
      rw [beq_self]; rfl
    rw [e]
    exact cone_mono pr J j j (rng j) [j] (List.Mem.head _)
  | step i u hNi hJi hu hJu ih =>
    have hui : u < i := hpr i u hu
    have hij : i <= j := need_le pr J j hpr i hNi
    obtain ⟨A, eA, hA⟩ := rng_split u j (Nat.le_trans (Nat.le_of_lt hui) hij)
    have hC : coneL pr J j = coneF pr J j (coneF pr J j [] A) (u :: rng u) := by
      show coneF pr J j [] (rng (j + 1)) = _
      rw [eA, cone_app]
    rw [hC] at ih
    have hiA : i ∈ coneF pr J j [] A := by
      cases cone_sub pr J j i (u :: rng u) _ ih with
      | inl q => exact q
      | inr q =>
        cases q with
        | head => exact absurd hui (Nat.lt_irrefl _)
        | tail _ q' => exact absurd (Nat.lt_trans hui (mem_rng_lt i u q')) (Nat.lt_irrefl u)
    rw [hC]
    show u ∈ coneF pr J j (match incl pr J j u (coneF pr J j [] A) with | true => u :: _ | false => _) (rng u)
    have e : incl pr J j u (coneF pr J j [] A) = true := by
      show (Nat.beq u j || (!(J u) && anyPr pr J u (coneF pr J j [] A))) = true
      rw [hJu, anyPr_of pr J u i hJi hu _ hiA]
      cases Nat.beq u j <;> rfl
    rw [e]
    exact cone_mono pr J j u (rng u) _ (List.Mem.head _)

end Found.Pnp1281

#print axioms Found.Pnp1281.anyPr_true
#print axioms Found.Pnp1281.anyPr_of
#print axioms Found.Pnp1281.cone_mono
#print axioms Found.Pnp1281.cone_sub
#print axioms Found.Pnp1281.cone_need
#print axioms Found.Pnp1281.cone_app
#print axioms Found.Pnp1281.mem_rng_lt
#print axioms Found.Pnp1281.rng_split
#print axioms Found.Pnp1281.need_le
#print axioms Found.Pnp1281.need_cone
