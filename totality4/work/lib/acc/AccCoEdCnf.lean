/-
  lib/acc/AccCoEdCnf.lean — T46 shared library, P vs NP cell 5' (combination C3a of work/PNP_MAG.md): a CNF with O(n)
  clauses that is satisfiable exactly when element distinctness fails. Variables are pairs (tag, index):
  tag 0 = input bit p (fixed by the unit clauses unitX x), tag 1 = a_i (block i picked first), tag 2 = b_j (block j
  picked second), tag 3 = y_t (bit t of the first picked block), tag 4 = z_t (bit t of the second picked block).
  Clauses: some a, some b, never a_i and b_i, a_i → (y_t ↔ x(r·i+t)), b_j → (z_t ↔ x(r·j+t)), y_t ↔ z_t.
    co_ed_sound      a satisfying assignment of phi ++ unitX x gives two different equal blocks: edB K r x = false
    co_ed_complete   edB K r x = false ⇒ an assignment satisfies phi ++ unitX x
    len_phi          |phi| = 2 + (K+1) + 4(K+1)r + 2r clauses: two of K+1 literals, the others of at most 3
  Every clause of phi is fixed; x enters only through the unit clauses, so x ↦ (encoding of phi ++ unitX x) is a
  projection — with a binary encoding of indices its length is O(n log n) (AccNechProj.proj_lb then gives SAT).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechProj

namespace LibAccCoEdCnf
open LibAccNechSep LibAccNechCount LibAccNechED

abbrev Lit := Bool × (Nat × Nat)

def litT (α : Nat × Nat → Bool) (l : Lit) : Bool := cond l.1 (α l.2) (!α l.2)

def clT (α : Nat × Nat → Bool) : List Lit → Bool
  | [] => false
  | l :: c => litT α l || clT α c

def cnfT (α : Nat × Nat → Bool) : List (List Lit) → Bool
  | [] => true
  | c :: f => clT α c && cnfT α f

def joinL {β : Type} : List (List β) → List β
  | [] => []
  | l :: ls => l ++ joinL ls

def cl1 (K : Nat) : List Lit := LibAccMcsp.mapB (fun i => (true, (1, i))) (rng (K + 1))
def cl2 (K : Nat) : List Lit := LibAccMcsp.mapB (fun i => (true, (2, i))) (rng (K + 1))
def cl3 (K : Nat) : List (List Lit) := LibAccMcsp.mapB (fun i => [(false, (1, i)), (false, (2, i))]) (rng (K + 1))
def selCl (tg sel r i t : Nat) : List (List Lit) :=
  [[(false, (sel, i)), (false, (tg, t)), (true, (0, r * i + t))], [(false, (sel, i)), (true, (tg, t)), (false, (0, r * i + t))]]
def cl4 (K r tg sel : Nat) : List (List Lit) :=
  joinL (LibAccMcsp.mapB (fun i => joinL (LibAccMcsp.mapB (fun t => selCl tg sel r i t) (rng r))) (rng (K + 1)))
def cl6 (r : Nat) : List (List Lit) :=
  joinL (LibAccMcsp.mapB (fun t => [[(false, (3, t)), (true, (4, t))], [(true, (3, t)), (false, (4, t))]]) (rng r))

def phi (K r : Nat) : List (List Lit) := cl1 K :: cl2 K :: (cl3 K ++ (cl4 K r 3 1 ++ (cl4 K r 4 2 ++ cl6 r)))

def unitX (x : Nat → Bool) (n : Nat) : List (List Lit) := LibAccMcsp.mapB (fun p => [(x p, (0, p))]) (rng n)

theorem cnf_mem (α : Nat × Nat → Bool) : ∀ f : List (List Lit), cnfT α f = true → ∀ c, LibAccMcsp.Mem c f → clT α c = true
  | [], _, _, h => nomatch h
  | d :: f, h, c, hc => by
    have h' := and_true_l (show (clT α d && cnfT α f) = true from h)
    match hc with
    | Or.inl e => rw [e]; exact h'.1
    | Or.inr hc' => exact cnf_mem α f h'.2 c hc'

theorem cnf_of_mem (α : Nat × Nat → Bool) : ∀ f : List (List Lit), (∀ c, LibAccMcsp.Mem c f → clT α c = true) → cnfT α f = true
  | [], _ => rfl
  | d :: f, h => by
    show (clT α d && cnfT α f) = true
    rw [h d (Or.inl rfl), cnf_of_mem α f (fun c hc => h c (Or.inr hc))]; rfl

theorem cl_mem (α : Nat × Nat → Bool) : ∀ c : List Lit, clT α c = true → ∃ l, LibAccMcsp.Mem l c ∧ litT α l = true
  | [], h => Bool.noConfusion h
  | l :: c, h => by
    cases hl : litT α l with
    | true => exact ⟨l, Or.inl rfl, hl⟩
    | false =>
      have h' : (litT α l || clT α c) = true := h
      rw [hl] at h'
      match cl_mem α c h' with
      | ⟨l', hm, ht⟩ => exact ⟨l', Or.inr hm, ht⟩

theorem cl_of_mem (α : Nat × Nat → Bool) : ∀ c : List Lit, ∀ l, LibAccMcsp.Mem l c → litT α l = true → clT α c = true
  | [], _, h, _ => nomatch h
  | l' :: c, l, hm, ht => by
    show (litT α l' || clT α c) = true
    match hm with
    | Or.inl e => rw [← e, ht]; rfl
    | Or.inr hm' => rw [cl_of_mem α c l hm' ht]; exact or_true_r _

theorem mem_join {β : Type} (b : β) : ∀ ls : List (List β), ∀ l, LibAccMcsp.Mem l ls → LibAccMcsp.Mem b l → LibAccMcsp.Mem b (joinL ls)
  | [], _, h, _ => nomatch h
  | l' :: ls, l, hl, hb => match hl with
    | Or.inl e => LibAccMcsp.mem_app_l _ _ _ (by rw [← e]; exact hb)
    | Or.inr hl' => LibAccMcsp.mem_app_r _ _ _ (mem_join b ls l hl' hb)

theorem join_mem {β : Type} (b : β) : ∀ ls : List (List β), LibAccMcsp.Mem b (joinL ls) → ∃ l, LibAccMcsp.Mem l ls ∧ LibAccMcsp.Mem b l
  | [], h => nomatch h
  | l :: ls, h => match LibAccMcsp.mem_app b l (joinL ls) h with
    | Or.inl h1 => ⟨l, Or.inl rfl, h1⟩
    | Or.inr h1 => match join_mem b ls h1 with
      | ⟨l', h2, h3⟩ => ⟨l', Or.inr h2, h3⟩

theorem mem_rngM : ∀ n x, x < n → LibAccMcsp.Mem x (rng n)
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | n + 1, x, h => match Nat.decEq x n with
    | isTrue e => Or.inl e
    | isFalse e => Or.inr (mem_rngM n x (LibAccMagNof.fm_lt.lt_of_lt_succ_ne' h e))

theorem rngM_lt : ∀ n x, LibAccMcsp.Mem x (rng n) → x < n
  | 0, _, h => nomatch h
  | n + 1, x, h => match h with
    | Or.inl e => by rw [e]; exact Nat.lt_succ_self n
    | Or.inr h' => Nat.lt_succ_of_lt (rngM_lt n x h')

theorem unit_fix (α : Nat × Nat → Bool) (x : Nat → Bool) (n : Nat) (h : cnfT α (unitX x n) = true) :
    ∀ p, p < n → α (0, p) = x p := fun p hp => by
  have hc := cnf_mem α _ h _ (LibAccMcsp.mem_map (fun p => [(x p, (0, p))]) p _ (mem_rngM n p hp))
  have hc' : (litT α (x p, (0, p)) || false) = true := hc
  have hl : cond (x p) (α (0, p)) (!α (0, p)) = true := by
    cases e : litT α (x p, (0, p)) with
    | true => exact e
    | false => rw [e] at hc'; exact Bool.noConfusion hc'
  cases hx : x p with
  | true => rw [hx] at hl; exact hl
  | false => rw [hx] at hl; cases e : α (0, p) with
    | false => rfl
    | true => rw [e] at hl; exact Bool.noConfusion hl

theorem cnf_app (α : Nat × Nat → Bool) (f g : List (List Lit)) (h : cnfT α (f ++ g) = true) : cnfT α f = true ∧ cnfT α g = true :=
  ⟨cnf_of_mem α f (fun c hc => cnf_mem α _ h c (LibAccMcsp.mem_app_l _ _ _ hc)),
   cnf_of_mem α g (fun c hc => cnf_mem α _ h c (LibAccMcsp.mem_app_r _ _ _ hc))⟩

theorem lit_neg {α : Nat × Nat → Bool} {v : Nat × Nat} (h : litT α (false, v) = true) : α v = false := by
  have h' : (!α v) = true := h
  cases e : α v with
  | false => rfl
  | true => rw [e] at h'; exact Bool.noConfusion h'

/-- the select clauses force y_t = x(r·i+t) once a_i holds. -/
theorem sel_val (α : Nat × Nat → Bool) (K r tg sel i t : Nat) (hi : i < K + 1) (ht : t < r)
    (h : cnfT α (cl4 K r tg sel) = true) (ha : α (sel, i) = true) : α (tg, t) = α (0, r * i + t) := by
  have hm : ∀ c, LibAccMcsp.Mem c (selCl tg sel r i t) → clT α c = true := fun c hc =>
    cnf_mem α _ h c (mem_join c _ _ (LibAccMcsp.mem_map _ i _ (mem_rngM _ i hi))
      (mem_join c _ _ (LibAccMcsp.mem_map _ t _ (mem_rngM _ t ht)) hc))
  have c1 : (cond false (α (sel, i)) (!α (sel, i)) || (cond false (α (tg, t)) (!α (tg, t)) ||
      (cond true (α (0, r * i + t)) (!α (0, r * i + t)) || false))) = true := hm _ (Or.inl rfl)
  have c2 : (cond false (α (sel, i)) (!α (sel, i)) || (cond true (α (tg, t)) (!α (tg, t)) ||
      (cond false (α (0, r * i + t)) (!α (0, r * i + t)) || false))) = true := hm _ (Or.inr (Or.inl rfl))
  rw [ha] at c1 c2
  cases e1 : α (tg, t) <;> cases e2 : α (0, r * i + t) <;> rw [e1, e2] at c1 c2 <;>
    first | rfl | exact Bool.noConfusion c1 | exact Bool.noConfusion c2

theorem dup_some (x : Nat → Bool) (r : Nat) : ∀ k, dupB (blks x r k) = true → ∃ j j', j < j' ∧ j' < k ∧ blk x r j = blk x r j'
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : (memL (blk x r k) (blks x r k) || dupB (blks x r k)) = true := h
    cases hm : memL (blk x r k) (blks x r k) with
    | true =>
      have : ∀ k', memL (blk x r k) (blks x r k') = true → ∃ j, j < k' ∧ blk x r j = blk x r k := by
        intro k'; induction k' with
        | zero => intro e; exact Bool.noConfusion e
        | succ k' ih =>
          intro e
          have e' : (beqL (blk x r k) (blk x r k') || memL (blk x r k) (blks x r k')) = true := e
          cases hb : beqL (blk x r k) (blk x r k') with
          | true => exact ⟨k', Nat.lt_succ_self k', (beqL_eq _ _ hb).symm⟩
          | false =>
            rw [hb] at e'
            match ih e' with
            | ⟨j, hj, hj2⟩ => exact ⟨j, Nat.lt_succ_of_lt hj, hj2⟩
      match this k hm with
      | ⟨j, hj, e⟩ => exact ⟨j, k, hj, Nat.lt_succ_self k, e⟩
    | false =>
      rw [hm] at h'
      match dup_some x r k h' with
      | ⟨j, j', a, b, e⟩ => exact ⟨j, j', a, Nat.lt_succ_of_lt b, e⟩

theorem lt_mul_blk (r i t K : Nat) (hi : i < K + 1) (ht : t < r) : r * i + t < (K + 1) * r := by
  have h1 : r * i + t < r * i + r := Nat.add_lt_add_left ht _
  have h2 : r * i + r = r * (i + 1) := rfl
  have h3 : r * (i + 1) ≤ r * (K + 1) := Nat.mul_le_mul_left r hi
  rw [Nat.mul_comm (K + 1) r]
  exact Nat.lt_of_lt_of_le h1 (h2 ▸ h3)

/-- **Soundness**: a satisfying assignment shows two different equal blocks. -/
theorem co_ed_sound (K r : Nat) (x : Nat → Bool) (α : Nat × Nat → Bool)
    (h : cnfT α (phi K r ++ unitX x ((K + 1) * r)) = true) : edB K r x = false := by
  have hs := cnf_app α _ _ h
  have hx := unit_fix α x _ hs.2
  have hp : (clT α (cl1 K) && (clT α (cl2 K) && cnfT α (cl3 K ++ (cl4 K r 3 1 ++ (cl4 K r 4 2 ++ cl6 r))))) = true := hs.1
  have h1 := and_true_l hp
  have h2 := and_true_l h1.2
  have h3 := cnf_app α _ _ h2.2
  have h4 := cnf_app α _ _ h3.2
  have h5 := cnf_app α _ _ h4.2
  match cl_mem α _ h1.1, cl_mem α _ h2.1 with
  | ⟨la, hla, hta⟩, ⟨lb, hlb, htb⟩ =>
    match LibAccMcsp.mem_map_inv _ la _ hla, LibAccMcsp.mem_map_inv _ lb _ hlb with
    | ⟨i, hi, ei⟩, ⟨j, hj, ej⟩ =>
      have hi' := rngM_lt _ i hi
      have hj' := rngM_lt _ j hj
      have ha : α (1, i) = true := by rw [ei] at hta; exact hta
      have hb : α (2, j) = true := by rw [ej] at htb; exact htb
      have hij : i ≠ j := fun e => by
        have c := cnf_mem α _ h3.1 _ (LibAccMcsp.mem_map (fun i => [(false, (1, i)), (false, (2, i))]) i _ hi)
        have c' : ((!α (1, i)) || ((!α (2, i)) || false)) = true := c
        rw [ha, show α (2, i) = true by rw [e]; exact hb] at c'
        exact Bool.noConfusion c'
      refine ed_false K r x i j hi' hj' hij (rdF_congr r _ _ (fun t ht => ?_))
      have ey := sel_val α K r 3 1 i t hi' ht h4.1 ha
      have ez := sel_val α K r 4 2 j t hj' ht h5.1 hb
      have c := cnf_mem α _ h5.2 _ (mem_join _ _ _ (LibAccMcsp.mem_map _ t _ (mem_rngM _ t ht)) (Or.inl rfl))
      have c2 := cnf_mem α _ h5.2 _ (mem_join _ _ _ (LibAccMcsp.mem_map _ t _ (mem_rngM _ t ht)) (Or.inr (Or.inl rfl)))
      have c' : ((!α (3, t)) || (α (4, t) || false)) = true := c
      have c2' : (α (3, t) || ((!α (4, t)) || false)) = true := c2
      have eyz : α (3, t) = α (4, t) := by
        cases e1 : α (3, t) <;> cases e2 : α (4, t) <;> rw [e1, e2] at c' c2' <;>
          first | rfl | exact Bool.noConfusion c' | exact Bool.noConfusion c2'
      rw [← hx _ (lt_mul_blk r i t K hi' ht), ← hx _ (lt_mul_blk r j t K hj' ht), ← ey, ← ez, eyz]

def wit (x : Nat → Bool) (r j j' : Nat) : Nat × Nat → Bool
  | (0, p) => x p
  | (1, i) => Nat.beq i j
  | (2, i) => Nat.beq i j'
  | (3, t) => x (r * j + t)
  | (4, t) => x (r * j' + t)
  | (_ + 5, _) => false

theorem selcl_ok (x : Nat → Bool) (r j j' tg sel i t : Nat) (hv : wit x r j j' (tg, t) = cond (Nat.beq i (cond (Nat.beq sel 1) j j')) (x (r * i + t)) (wit x r j j' (tg, t)))
    (hs : wit x r j j' (sel, i) = Nat.beq i (cond (Nat.beq sel 1) j j')) :
    ∀ c, LibAccMcsp.Mem c (selCl tg sel r i t) → clT (wit x r j j') c = true := by
  intro c hc
  have key : ∀ (a v w : Bool), cond a w v = v → (a = true → v = w) →
      ((!a) || ((!v) || (w || false))) = true ∧ ((!a) || (v || ((!w) || false))) = true := by
    intro a v w _ h2
    cases a with
    | false => exact ⟨rfl, rfl⟩
    | true => rw [h2 rfl]; cases w <;> exact ⟨rfl, rfl⟩
  have k := key (Nat.beq i (cond (Nat.beq sel 1) j j')) (wit x r j j' (tg, t)) (x (r * i + t)) hv.symm
    (fun ha => by rw [hv, ha]; rfl)
  match hc with
  | Or.inl e => rw [e]; show ((!wit x r j j' (sel, i)) || ((!wit x r j j' (tg, t)) || (x (r * i + t) || false))) = true
                rw [hs]; exact k.1
  | Or.inr (Or.inl e) => rw [e]; show ((!wit x r j j' (sel, i)) || (wit x r j j' (tg, t) || ((!x (r * i + t)) || false))) = true
                         rw [hs]; exact k.2
  | Or.inr (Or.inr h) => exact nomatch h

theorem cl4_ok (x : Nat → Bool) (r K j j' tg sel : Nat)
    (h : ∀ i t, wit x r j j' (tg, t) = cond (Nat.beq i (cond (Nat.beq sel 1) j j')) (x (r * i + t)) (wit x r j j' (tg, t)))
    (hs : ∀ i, wit x r j j' (sel, i) = Nat.beq i (cond (Nat.beq sel 1) j j')) :
    cnfT (wit x r j j') (cl4 K r tg sel) = true :=
  cnf_of_mem _ _ (fun c hc => match join_mem c _ hc with
    | ⟨l, hl, hcl⟩ => match LibAccMcsp.mem_map_inv _ l _ hl with
      | ⟨i, _, ei⟩ => by
        rw [ei] at hcl
        match join_mem c _ hcl with
        | ⟨l2, hl2, hc2⟩ => match LibAccMcsp.mem_map_inv _ l2 _ hl2 with
          | ⟨t, _, et⟩ => rw [et] at hc2; exact selcl_ok x r j j' tg sel i t (h i t) (hs i) c hc2)

/-- **Completeness**: if two blocks are equal, an explicit assignment satisfies the CNF. -/
theorem co_ed_complete (K r : Nat) (x : Nat → Bool) (h : edB K r x = false) :
    ∃ α, cnfT α (phi K r ++ unitX x ((K + 1) * r)) = true := by
  have hd : dupB (blks x r (K + 1)) = true := by
    have h' : (!dupB (blks x r (K + 1))) = false := h
    cases e : dupB (blks x r (K + 1)) with
    | true => rfl
    | false => rw [e] at h'; exact Bool.noConfusion h'
  match dup_some x r (K + 1) hd with
  | ⟨j, j', hjj, hj', e⟩ =>
    have hj : j < K + 1 := Nat.lt_trans hjj hj'
    have hne : Nat.beq j j' = false := LibAccNechED.beq_ne (fun ee => Nat.lt_irrefl j' (ee ▸ hjj))
    have hbit : ∀ t, t < r → x (r * j + t) = x (r * j' + t) := fun t ht => by
      have g1 := get_rdF r (fun t => x (r * j + t)) t ht
      have g2 := get_rdF r (fun t => x (r * j' + t)) t ht
      have e2 := congrArg (fun l => getB l t) e
      exact g1.symm.trans (e2.trans g2)
    refine ⟨wit x r j j', cnf_of_mem _ _ (fun c hc => ?_)⟩
    match LibAccMcsp.mem_app c _ _ hc with
    | Or.inr hu =>
      match LibAccMcsp.mem_map_inv _ c _ hu with
      | ⟨p, _, ep⟩ =>
        rw [ep]
        show (cond (x p) (x p) (!x p) || false) = true
        cases x p <;> rfl
    | Or.inl hph =>
      match hph with
      | Or.inl e1 => rw [e1]; exact cl_of_mem _ _ (true, (1, j)) (LibAccMcsp.mem_map (fun i => (true, (1, i))) j _ (mem_rngM _ j hj)) (LibMod.beq_self j)
      | Or.inr (Or.inl e1) => rw [e1]; exact cl_of_mem _ _ (true, (2, j')) (LibAccMcsp.mem_map (fun i => (true, (2, i))) j' _ (mem_rngM _ j' hj')) (LibMod.beq_self j')
      | Or.inr (Or.inr hr) =>
        have h4 := cl4_ok x r K j j' 3 1 (fun i t => by
            show x (r * j + t) = cond (Nat.beq i j) (x (r * i + t)) (x (r * j + t))
            cases hb : Nat.beq i j with
            | true => rw [Nat.eq_of_beq_eq_true hb]; rfl
            | false => rfl) (fun i => rfl)
        have h5 := cl4_ok x r K j j' 4 2 (fun i t => by
            show x (r * j' + t) = cond (Nat.beq i j') (x (r * i + t)) (x (r * j' + t))
            cases hb : Nat.beq i j' with
            | true => rw [Nat.eq_of_beq_eq_true hb]; rfl
            | false => rfl) (fun i => rfl)
        match LibAccMcsp.mem_app c _ _ hr with
        | Or.inl h3 =>
          match LibAccMcsp.mem_map_inv _ c _ h3 with
          | ⟨i, _, ei⟩ =>
            rw [ei]
            show ((!Nat.beq i j) || ((!Nat.beq i j') || false)) = true
            cases hb : Nat.beq i j with
            | false => rfl
            | true => rw [Nat.eq_of_beq_eq_true hb, hne]; rfl
        | Or.inr hr2 =>
          match LibAccMcsp.mem_app c _ _ hr2 with
          | Or.inl hc4 => exact cnf_mem _ _ h4 c hc4
          | Or.inr hr3 =>
            match LibAccMcsp.mem_app c _ _ hr3 with
            | Or.inl hc5 => exact cnf_mem _ _ h5 c hc5
            | Or.inr hc6 =>
              match join_mem c _ hc6 with
              | ⟨l, hl, hcl⟩ => match LibAccMcsp.mem_map_inv _ l _ hl with
                | ⟨t, ht, et⟩ =>
                  rw [et] at hcl
                  have eb := hbit t (rngM_lt _ t ht)
                  match hcl with
                  | Or.inl e3 =>
                    rw [e3]; show ((!x (r * j + t)) || (x (r * j' + t) || false)) = true
                    rw [eb]; cases x (r * j' + t) <;> rfl
                  | Or.inr (Or.inl e3) =>
                    rw [e3]; show (x (r * j + t) || ((!x (r * j' + t)) || false)) = true
                    rw [eb]; cases x (r * j' + t) <;> rfl
                  | Or.inr (Or.inr hh) => exact nomatch hh

/-- **co-ED is CNF-SAT of phi ++ unitX x.** -/
theorem co_ed_iff (K r : Nat) (x : Nat → Bool) :
    (edB K r x = false → ∃ α, cnfT α (phi K r ++ unitX x ((K + 1) * r)) = true) ∧
    (∀ α, cnfT α (phi K r ++ unitX x ((K + 1) * r)) = true → edB K r x = false) :=
  ⟨co_ed_complete K r x, co_ed_sound K r x⟩

theorem len_join_map {β γ : Type} (f : β → List γ) (c : Nat) (hf : ∀ a, (f a).length = c) :
    ∀ l : List β, (joinL (LibAccMcsp.mapB f l)).length = c * l.length
  | [] => rfl
  | a :: l => by
    show (f a ++ joinL (LibAccMcsp.mapB f l)).length = c * (l.length + 1)
    rw [lenApp, hf a, len_join_map f c hf l]
    generalize l.length = n; lib_nat

theorem len_cl4 (K r tg sel : Nat) : (cl4 K r tg sel).length = 2 * r * (K + 1) := by
  show (joinL (LibAccMcsp.mapB _ (rng (K + 1)))).length = _
  rw [len_join_map _ (2 * r) (fun i => by rw [len_join_map _ 2 (fun t => rfl), len_rng]), len_rng]

theorem len_cl6 (r : Nat) : (cl6 r).length = 2 * r := by
  show (joinL (LibAccMcsp.mapB _ (rng r))).length = _
  rw [len_join_map _ 2 (fun t => rfl), len_rng]

/-- **Size**: phi has 2 + (K+1) + 4(K+1)r + 2r clauses (linear in n = (K+1)r). -/
theorem len_phi (K r : Nat) : (phi K r).length = 2 + (K + 1) + 4 * (K + 1) * r + 2 * r := by
  show (cl3 K ++ (cl4 K r 3 1 ++ (cl4 K r 4 2 ++ cl6 r))).length + 1 + 1 = _
  rw [lenApp, lenApp, lenApp, len_cl4, len_cl4, len_cl6]
  show (LibAccMcsp.mapB _ (rng (K + 1))).length + (2 * r * (K + 1) + (2 * r * (K + 1) + 2 * r)) + 1 + 1 = _
  rw [len_map, len_rng]
  generalize K + 1 = a; lib_nat

end LibAccCoEdCnf

#print axioms LibAccCoEdCnf.cnf_mem
#print axioms LibAccCoEdCnf.cnf_of_mem
#print axioms LibAccCoEdCnf.cl_mem
#print axioms LibAccCoEdCnf.cl_of_mem
#print axioms LibAccCoEdCnf.mem_join
#print axioms LibAccCoEdCnf.join_mem
#print axioms LibAccCoEdCnf.mem_rngM
#print axioms LibAccCoEdCnf.rngM_lt
#print axioms LibAccCoEdCnf.unit_fix
#print axioms LibAccCoEdCnf.cnf_app
#print axioms LibAccCoEdCnf.lit_neg
#print axioms LibAccCoEdCnf.sel_val
#print axioms LibAccCoEdCnf.dup_some
#print axioms LibAccCoEdCnf.lt_mul_blk
#print axioms LibAccCoEdCnf.co_ed_sound
#print axioms LibAccCoEdCnf.selcl_ok
#print axioms LibAccCoEdCnf.cl4_ok
#print axioms LibAccCoEdCnf.co_ed_complete
#print axioms LibAccCoEdCnf.co_ed_iff
#print axioms LibAccCoEdCnf.len_join_map
#print axioms LibAccCoEdCnf.len_cl4
#print axioms LibAccCoEdCnf.len_cl6
#print axioms LibAccCoEdCnf.len_phi
