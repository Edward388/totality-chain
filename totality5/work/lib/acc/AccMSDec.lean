/-
  lib/acc/AccMSDec.lean — T46 shared library, P vs NP cell 5' (round 614, Yu ladder Y8a). Deciding the minimum-support
  condition over a field with finitely many scalars (such as F_3), without excluded middle: either MS F N a U holds,
  or there is an explicit independent list W in span(U) with |W| >= 1 and support below a |W| (ms_dec). The span is
  covered by the finitely many combinations lcF U c with c from allC (all coefficient vectors over the scalar list),
  lists of such vectors are enumerated (tups, upto), independence is decided by memD (indD), and any W in the span is
  replaced by an enumerated list equal to it on the N coordinates (exists_rep, EqL), which keeps independence and
  support (indep_eqL, suppL_eqL).
    bindL, mem_bindL, bindL_mem, allC, allC_full, lcF_cg, tups, tups_mem, tups_of, upto, upto_mem, upto_of, EqL,
    eqL_len, lcF_eqL, indep_eqL, anyNZ_eqL, suppL_eqL, exists_rep, indep_tail, indD, findD, ms_dec
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYuBig
namespace LibAccMSDec
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccVecSp (lcF InSp inSp_lcF lcF_inSp)
open LibAccEch2 (Indep)
open LibAccMS (anyNZ suppL MS)
open LibAccElim (memD not_in_of_indep indep_cons steinitz)
open LibAccQExt (mem_app_or mem_map_inv)
open LibAccLem6 (mem_app_l mem_app_r)
open LibAccLift (mem_map_of)
open LibAccRm (beq_lt)

def bindL {X Y : Type} (f : X → List Y) : List X → List Y
  | [] => []
  | x :: L => f x ++ bindL f L

theorem mem_bindL {X Y : Type} (f : X → List Y) : ∀ (L : List X) x y, x ∈ L → y ∈ f x → y ∈ bindL f L
  | [], _, _, h, _ => nomatch h
  | a :: L, x, y, h, hy => by
    cases h with
    | head => exact mem_app_l y (f a) (bindL f L) hy
    | tail _ h2 => exact mem_app_r y (f a) (bindL f L) (mem_bindL f L x y h2 hy)

theorem bindL_mem {X Y : Type} (f : X → List Y) : ∀ (L : List X) y, y ∈ bindL f L → ∃ x, x ∈ L ∧ y ∈ f x
  | [], _, h => nomatch h
  | a :: L, y, h => by
    cases mem_app_or (f a) (bindL f L) y h with
    | inl h1 => exact ⟨a, List.Mem.head L, h1⟩
    | inr h2 => obtain ⟨x, hx, hy⟩ := bindL_mem f L y h2; exact ⟨x, List.Mem.tail a hx, hy⟩

variable {R : Type} {K : CRing R}

/-- All coefficient vectors on 0, ..., B - 1 with entries from sc (zero beyond). -/
def allC (K : CRing R) (sc : List R) : Nat → List (Nat → R)
  | 0 => [fun _ => K.zero]
  | B + 1 => bindL (fun c => sc.map (fun v => fun j => cond (Nat.beq j B) v (c j))) (allC K sc B)

theorem allC_full (sc : List R) (hsc : ∀ c, c ∈ sc) : ∀ B (a : Nat → R), ∃ c, c ∈ allC K sc B ∧ ∀ j, j < B → c j = a j
  | 0, _ => ⟨fun _ => K.zero, List.Mem.head _, fun j h => absurd h (Nat.not_lt_zero j)⟩
  | B + 1, a => by
    obtain ⟨c, hc, he⟩ := allC_full sc hsc B a
    refine ⟨fun j => cond (Nat.beq j B) (a B) (c j), mem_bindL _ (allC K sc B) c _ hc
      (mem_map_of (fun v => fun j => cond (Nat.beq j B) v (c j)) sc (a B) (hsc (a B))), fun j hj => ?_⟩
    cases Nat.lt_or_ge j B with
    | inl h => show cond (Nat.beq j B) (a B) (c j) = a j; rw [beq_lt j B h]; exact he j h
    | inr h =>
      have e : j = B := Nat.le_antisymm (Nat.le_of_lt_succ hj) h
      subst e
      show cond (Nat.beq j j) (a j) (c j) = a j
      rw [LibAccSqZero.beq_self' j]; rfl

theorem lcF_cg : ∀ (L : List (Nat → R)) (a b : Nat → R), (∀ i, i < L.length → a i = b i) → ∀ j, lcF K L a j = lcF K L b j
  | [], _, _, _, _ => rfl
  | v :: L, a, b, h, j => by
    show K.add (K.mul (a 0) (v j)) (lcF K L (fun i => a (i + 1)) j) = K.add (K.mul (b 0) (v j)) (lcF K L (fun i => b (i + 1)) j)
    rw [h 0 (Nat.zero_lt_succ _), lcF_cg L (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) j]

/-- Lists of length i with entries from P. -/
def tups {X : Type} (P : List X) : Nat → List (List X)
  | 0 => [[]]
  | i + 1 => bindL (fun w => (tups P i).map (List.cons w)) P

theorem tups_mem {X : Type} (P : List X) : ∀ i W, W ∈ tups P i → W.length = i ∧ ∀ w, w ∈ W → w ∈ P
  | 0, W, h => by
    cases h with
    | head => exact ⟨rfl, fun _ h => nomatch h⟩
    | tail _ h2 => exact nomatch h2
  | i + 1, W, h => by
    obtain ⟨w, hw, h2⟩ := bindL_mem _ P W h
    obtain ⟨V, hV, e⟩ := mem_map_inv (List.cons w) (tups P i) W h2
    obtain ⟨hl, hm⟩ := tups_mem P i V hV
    subst e
    refine ⟨congrArg (· + 1) hl, fun x hx => ?_⟩
    cases hx with
    | head => exact hw
    | tail _ h3 => exact hm x h3

theorem tups_of {X : Type} (P : List X) : ∀ W : List X, (∀ w, w ∈ W → w ∈ P) → W ∈ tups P W.length
  | [], _ => List.Mem.head _
  | w :: W, h => mem_bindL _ P w (w :: W) (h w (List.Mem.head W))
      (mem_map_of (List.cons w) (tups P W.length) W (tups_of P W (fun x hx => h x (List.Mem.tail w hx))))

/-- Lists of length at most k with entries from P. -/
def upto {X : Type} (P : List X) : Nat → List (List X)
  | 0 => tups P 0
  | k + 1 => upto P k ++ tups P (k + 1)

theorem upto_mem {X : Type} (P : List X) : ∀ k W, W ∈ upto P k → ∃ i, W ∈ tups P i
  | 0, W, h => ⟨0, h⟩
  | k + 1, W, h => by
    cases mem_app_or (upto P k) (tups P (k + 1)) W h with
    | inl h1 => exact upto_mem P k W h1
    | inr h2 => exact ⟨k + 1, h2⟩

theorem upto_of {X : Type} (P : List X) (i : Nat) (W : List X) (hW : W ∈ tups P i) : ∀ k, i ≤ k → W ∈ upto P k
  | 0, h => by
    have e : i = 0 := Nat.le_antisymm h (Nat.zero_le i)
    subst e; exact hW
  | k + 1, h => by
    cases Nat.lt_or_ge i (k + 1) with
    | inl hl => exact mem_app_l W (upto P k) (tups P (k + 1)) (upto_of P i W hW k (Nat.le_of_lt_succ hl))
    | inr hg =>
      have e : i = k + 1 := Nat.le_antisymm h hg
      subst e; exact mem_app_r W (upto P k) (tups P (k + 1)) hW

/-- Elementwise equality on the first N coordinates. -/
inductive EqL (N : Nat) : List (Nat → R) → List (Nat → R) → Prop
  | nil : EqL N [] []
  | cons (w w' : Nat → R) (W W' : List (Nat → R)) : (∀ j, j < N → w j = w' j) → EqL N W W' → EqL N (w :: W) (w' :: W')

theorem eqL_len (N : Nat) (W W' : List (Nat → R)) (h : EqL N W W') : W'.length = W.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

theorem lcF_eqL (N : Nat) (W W' : List (Nat → R)) (h : EqL N W W') : ∀ c j, j < N → lcF K W c j = lcF K W' c j := by
  induction h with
  | nil => intro _ _ _; rfl
  | cons w w' W W' hw _ ih =>
    intro c j hj
    show K.add (K.mul (c 0) (w j)) (lcF K W (fun i => c (i + 1)) j) = K.add (K.mul (c 0) (w' j)) (lcF K W' (fun i => c (i + 1)) j)
    rw [hw j hj, ih _ j hj]

theorem indep_eqL (N : Nat) (W W' : List (Nat → R)) (h : EqL N W W') (hi : Indep K N W) : Indep K N W' := by
  intro c hc i hil
  refine hi c (fun j hj => (lcF_eqL N W W' h c j hj).trans (hc j hj)) i ?_
  rw [← eqL_len N W W' h]; exact hil

theorem anyNZ_eqL (dz : R → Bool) (N : Nat) (W W' : List (Nat → R)) (h : EqL N W W') : ∀ j, j < N → anyNZ dz W j = anyNZ dz W' j := by
  induction h with
  | nil => intro _ _; rfl
  | cons w w' W W' hw _ ih =>
    intro j hj
    show (!dz (w j) || anyNZ dz W j) = (!dz (w' j) || anyNZ dz W' j)
    rw [hw j hj, ih j hj]

theorem suppL_eqL (dz : R → Bool) (N : Nat) (W W' : List (Nat → R)) (h : EqL N W W') : ∀ n, n ≤ N → suppL dz W n = suppL dz W' n
  | 0, _ => rfl
  | n + 1, hn => by
    show suppL dz W n + cond (anyNZ dz W n) 1 0 = suppL dz W' n + cond (anyNZ dz W' n) 1 0
    rw [suppL_eqL dz N W W' h n (Nat.le_of_succ_le hn), anyNZ_eqL dz N W W' h n hn]

/-- Every list in the span has an enumerated twin. -/
theorem exists_rep (sc : List R) (hsc : ∀ c, c ∈ sc) (N : Nat) (U : List (Nat → R)) :
    ∀ W : List (Nat → R), (∀ w, w ∈ W → InSp K N U w) →
      ∃ W', EqL N W W' ∧ ∀ w', w' ∈ W' → w' ∈ (allC K sc U.length).map (lcF K U)
  | [], _ => ⟨[], EqL.nil, fun _ h => nomatch h⟩
  | w :: W, h => by
    obtain ⟨W', hE, hm⟩ := exists_rep sc hsc N U W (fun x hx => h x (List.Mem.tail w hx))
    obtain ⟨a, ha⟩ := inSp_lcF K N U w (h w (List.Mem.head W))
    obtain ⟨c, hc, hce⟩ := allC_full (K := K) sc hsc U.length a
    refine ⟨lcF K U c :: W', EqL.cons w _ W W' (fun j hj => (ha j hj).trans (lcF_cg U a c (fun i hi => (hce i hi).symm) j)) hE,
      fun x hx => ?_⟩
    cases hx with
    | head => exact mem_map_of (lcF K U) _ c hc
    | tail _ h2 => exact hm x h2

theorem indep_tail (N : Nat) (w : Nat → R) (W : List (Nat → R)) (hi : Indep K N (w :: W)) : Indep K N W := by
  intro c hc i hil
  let c' : Nat → R := fun i => Nat.casesOn (motive := fun _ => R) i K.zero c
  have h := hi c' (fun j hj => by
    show K.add (K.mul K.zero (w j)) (lcF K W c j) = K.zero
    rw [hc j hj]; lib_ring) (i + 1) (Nat.succ_lt_succ hil)
  exact h

theorem indD (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) : ∀ W : List (Nat → R), Indep K N W ∨ ¬ Indep K N W
  | [] => Or.inl (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  | w :: W => by
    cases indD F h1 N W with
    | inr h => exact Or.inr (fun hi => h (indep_tail N w W hi))
    | inl h =>
      cases memD F N W w with
      | inl hs => exact Or.inr (fun hi => not_in_of_indep F h1 N w W hi hs)
      | inr hn => exact Or.inl (indep_cons F N w W h hn)

theorem findD {X : Type} (P : X → Prop) (d : ∀ x, P x ∨ ¬ P x) : ∀ L : List X, (∃ x, x ∈ L ∧ P x) ∨ (∀ x, x ∈ L → ¬ P x)
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: L => by
    cases d a with
    | inl h => exact Or.inl ⟨a, List.Mem.head L, h⟩
    | inr h =>
      cases findD P d L with
      | inl q => obtain ⟨x, hx, hp⟩ := q; exact Or.inl ⟨x, List.Mem.tail a hx, hp⟩
      | inr q => exact Or.inr (fun x hx => by
          cases hx with
          | head => exact h
          | tail _ h2 => exact q x h2)

/-- **The minimum-support condition is decidable.** -/
theorem ms_dec (F : Fld K) (h1 : F.dz K.one = false) (sc : List R) (hsc : ∀ c, c ∈ sc) (N : Nat) (a : Nat → Nat)
    (U : List (Nat → R)) :
    MS F N a U ∨ ∃ W, Indep K N W ∧ (∀ w, w ∈ W → InSp K N U w) ∧ 1 ≤ W.length ∧ suppL F.dz W N < a W.length := by
  let P := (allC K sc U.length).map (lcF K U)
  let Q : List (Nat → R) → Prop := fun W => Indep K N W ∧ 1 ≤ W.length ∧ suppL F.dz W N < a W.length
  have dQ : ∀ W, Q W ∨ ¬ Q W := by
    intro W
    cases indD F h1 N W with
    | inr h => exact Or.inr (fun q => h q.1)
    | inl h =>
      cases Nat.lt_or_ge 0 W.length with
      | inr h0 => exact Or.inr (fun q => absurd (Nat.lt_of_lt_of_le q.2.1 h0) (Nat.lt_irrefl 0))
      | inl h0 =>
        cases Nat.lt_or_ge (suppL F.dz W N) (a W.length) with
        | inl hl => exact Or.inl ⟨h, h0, hl⟩
        | inr hg => exact Or.inr (fun q => absurd (Nat.lt_of_lt_of_le q.2.2 hg) (Nat.lt_irrefl _))
  cases findD Q dQ (upto P U.length) with
  | inl q =>
    obtain ⟨W, hW, hi, hl, hs⟩ := q
    obtain ⟨i, hti⟩ := upto_mem P U.length W hW
    refine Or.inr ⟨W, hi, fun w hw => ?_, hl, hs⟩
    obtain ⟨c, _, e⟩ := mem_map_inv (lcF K U) _ w ((tups_mem P i W hti).2 w hw)
    rw [e]; exact lcF_inSp K N U c
  | inr q =>
    refine Or.inl (fun W hi hW hl => ?_)
    obtain ⟨W', hE, hm⟩ := exists_rep sc hsc N U W hW
    have hlen := eqL_len N W W' hE
    have hle : W.length ≤ U.length := steinitz F h1 N U W hi hW
    have hin : W' ∈ upto P U.length := upto_of P W'.length W' (tups_of P W' hm) U.length (by rw [hlen]; exact hle)
    have hnq := q W' hin
    have hsupp := suppL_eqL F.dz N W W' hE N (Nat.le_refl N)
    cases Nat.lt_or_ge (suppL F.dz W N) (a W.length) with
    | inr hg => exact hg
    | inl hlt =>
      exfalso
      refine hnq ⟨indep_eqL N W W' hE hi, by rw [hlen]; exact hl, ?_⟩
      rw [← hsupp, hlen]; exact hlt

end LibAccMSDec

#print axioms LibAccMSDec.bindL
#print axioms LibAccMSDec.mem_bindL
#print axioms LibAccMSDec.bindL_mem
#print axioms LibAccMSDec.allC
#print axioms LibAccMSDec.allC_full
#print axioms LibAccMSDec.lcF_cg
#print axioms LibAccMSDec.tups
#print axioms LibAccMSDec.tups_mem
#print axioms LibAccMSDec.tups_of
#print axioms LibAccMSDec.upto
#print axioms LibAccMSDec.upto_mem
#print axioms LibAccMSDec.upto_of
#print axioms LibAccMSDec.EqL
#print axioms LibAccMSDec.eqL_len
#print axioms LibAccMSDec.lcF_eqL
#print axioms LibAccMSDec.indep_eqL
#print axioms LibAccMSDec.anyNZ_eqL
#print axioms LibAccMSDec.suppL_eqL
#print axioms LibAccMSDec.exists_rep
#print axioms LibAccMSDec.indep_tail
#print axioms LibAccMSDec.indD
#print axioms LibAccMSDec.findD
#print axioms LibAccMSDec.ms_dec
