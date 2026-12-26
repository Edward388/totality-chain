/-
  lib/acc/AccFacetLemma.lean — T46 shared library, P vs NP cell 5' (round 544). The facet lemma for XOR-of-MOD_3
  circuits (0/1 weights) computing the second count bit: if gate g0 is the only gate whose support contains the D
  distinct positions of M (D >= 4) and its table is non-constant, the circuit has at least D + 1 gates
  (facet_lemma). Each position i of M gives a gate containing M minus i but not i (facet_gate); these are pairwise
  distinct and differ from g0 (pigeonhole, LibPigeonhole.inj_le).
    rmv, mem_rmv, nd_rmv, len_rmv, allL_of_mem, facet_gate, fnd, fnd_spec, nth, mem_nth, nth_inj, facet_lemma
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOneFacet
import lib.Pigeonhole
namespace LibAccFacetLemma
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd allL allL_t beqT)
open LibAccOneFacet (one_facet exB exB_t exB_f)

def rmv (i : Nat) : List Nat → List Nat
  | [] => []
  | a :: L => cond (Nat.beq a i) (rmv i L) (a :: rmv i L)

theorem mem_rmv (i j : Nat) : ∀ L, memB (rmv i L) j = (memB L j && !Nat.beq j i)
  | [] => rfl
  | a :: L => by
    show memB (cond (Nat.beq a i) (rmv i L) (a :: rmv i L)) j = ((Nat.beq j a || memB L j) && !Nat.beq j i)
    cases ha : Nat.beq a i
    · show (Nat.beq j a || memB (rmv i L) j) = _
      rw [mem_rmv i j L]
      cases hj : Nat.beq j a
      · rfl
      · have e : j = a := beqT j a hj
        subst e
        rw [ha]; rfl
    · show memB (rmv i L) j = _
      rw [mem_rmv i j L]
      have e : a = i := beqT a i ha
      subst e
      cases hj : Nat.beq j a
      · rfl
      · cases memB L j <;> rfl

theorem nd_cons (a : Nat) (L : List Nat) (h : nd (a :: L) = true) : memB L a = false ∧ nd L = true := by
  have h' : (!memB L a && nd L) = true := h
  cases m : memB L a
  · rw [m] at h'; exact ⟨rfl, h'⟩
  · rw [m] at h'; exact Bool.noConfusion h'

theorem nd_rmv (i : Nat) : ∀ L, nd L = true → nd (rmv i L) = true
  | [] => fun _ => rfl
  | a :: L => fun h => by
    obtain ⟨m, n⟩ := nd_cons a L h
    show nd (cond (Nat.beq a i) (rmv i L) (a :: rmv i L)) = true
    cases Nat.beq a i
    · show (!memB (rmv i L) a && nd (rmv i L)) = true
      rw [mem_rmv, m, nd_rmv i L n]; rfl
    · exact nd_rmv i L n

theorem rmv_nomem (i : Nat) : ∀ L, memB L i = false → rmv i L = L
  | [] => fun _ => rfl
  | a :: L => fun h => by
    have h' : (Nat.beq i a || memB L i) = false := h
    cases hb : Nat.beq i a
    · rw [hb, Bool.false_or] at h'
      have hb' : Nat.beq a i = false := bne a i (fun e => by rw [e, bself] at hb; exact Bool.noConfusion hb)
      show cond (Nat.beq a i) (rmv i L) (a :: rmv i L) = a :: L
      rw [hb', rmv_nomem i L h']; rfl
    · rw [hb] at h'; exact Bool.noConfusion h'

theorem len_rmv (i : Nat) : ∀ L, nd L = true → memB L i = true → (rmv i L).length + 1 = L.length
  | [], _, h => Bool.noConfusion h
  | a :: L, hn, hm => by
    obtain ⟨m, n⟩ := nd_cons a L hn
    show (cond (Nat.beq a i) (rmv i L) (a :: rmv i L)).length + 1 = L.length + 1
    cases ha : Nat.beq a i
    · have hm' : (Nat.beq i a || memB L i) = true := hm
      have hia : Nat.beq i a = false := bne i a (fun e => by rw [e, bself] at ha; exact Bool.noConfusion ha)
      rw [hia, Bool.false_or] at hm'
      show (rmv i L).length + 1 + 1 = L.length + 1
      rw [len_rmv i L n hm']
    · have e : a = i := beqT a i ha
      subst e
      show (rmv a L).length + 1 = L.length + 1
      rw [rmv_nomem a L m]

theorem allL_of_mem (P : Nat → Bool) : ∀ L, (∀ j, memB L j = true → P j = true) → allL P L = true
  | [], _ => rfl
  | a :: L, h => by
    show (P a && allL P L) = true
    rw [h a (show (Nat.beq a a || memB L a) = true by rw [bself]; rfl),
      allL_of_mem P L (fun j hj => h j (show (Nat.beq j a || memB L j) = true by rw [hj, Bool.or_true]))]
    rfl

theorem mem_cons_rmv (M : List Nat) (i j : Nat) (hi : memB M i = true) : memB (i :: rmv i M) j = memB M j := by
  show (Nat.beq j i || memB (rmv i M) j) = memB M j
  rw [mem_rmv]
  cases h : Nat.beq j i
  · cases memB M j <;> rfl
  · have e : j = i := beqT j i h
    subst e; rw [hi]; rfl

/-- **Facet gate for position i of M.** -/
theorem facet_gate (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat) (g0 i : Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hg0 : g0 < r) (hc0 : allL (S g0) M = true)
    (huniq : ∀ g, g < r → g ≠ g0 → allL (S g) M = false) (hnc : nc (t g0) = true) (hi : memB M i = true) :
    ∃ g, g < r ∧ g ≠ g0 ∧ allL (S g) (rmv i M) = true ∧ S g i = false := by
  have hnd' : nd (i :: rmv i M) = true := by
    show (!memB (rmv i M) i && nd (rmv i M)) = true
    rw [mem_rmv, bself, nd_rmv i M hnd]; cases memB M i <;> rfl
  have hlen' : (rmv i M).length = k + 3 := by
    have q := len_rmv i M hnd hi
    rw [hlen] at q
    exact Nat.succ.inj q
  refine one_facet n r k S t (rmv i M) i g0 hnd' hlen' (fun j hj => hlt j (by rw [← mem_cons_rmv M i j hi]; exact hj)) hC hg0
    (allL_of_mem _ _ (fun j hj => allL_t _ M hc0 j (by rw [← mem_cons_rmv M i j hi]; exact hj))) (fun g hg hne => ?_) hnc
  cases a : allL (S g) (i :: rmv i M)
  · rfl
  · have b := huniq g hg hne
    rw [allL_of_mem _ M (fun j hj => allL_t _ _ a j (by rw [mem_cons_rmv M i j hi]; exact hj))] at b
    exact Bool.noConfusion b

/-- Least g < r with p g (r if none). -/
def fnd (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => cond (exB p r) (fnd p r) r

theorem fnd_spec (p : Nat → Bool) : ∀ r, exB p r = true → fnd p r < r ∧ p (fnd p r) = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    have h' : (exB p r || p r) = true := h
    show cond (exB p r) (fnd p r) r < r + 1 ∧ p (cond (exB p r) (fnd p r) r) = true
    cases a : exB p r
    · rw [a, Bool.false_or] at h'; exact ⟨Nat.lt_succ_self r, h'⟩
    · obtain ⟨l, q⟩ := fnd_spec p r a; exact ⟨Nat.lt_succ_of_lt l, q⟩

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: L, k + 1 => nth L k

theorem mem_nth : ∀ (L : List Nat) (a : Nat), a < L.length → memB L (nth L a) = true
  | [], a, h => absurd h (Nat.not_lt_zero a)
  | b :: L, 0, _ => show (Nat.beq b b || memB L b) = true by rw [bself]; rfl
  | b :: L, a + 1, h => show (Nat.beq (nth L a) b || memB L (nth L a)) = true by
      rw [mem_nth L a (Nat.lt_of_succ_lt_succ h), Bool.or_true]

theorem nth_inj : ∀ (L : List Nat), nd L = true → ∀ a b, a < L.length → b < L.length → nth L a = nth L b → a = b
  | [], _, a, _, h, _, _ => absurd h (Nat.not_lt_zero a)
  | c :: L, hn, a, b, ha, hb, e => by
    obtain ⟨m, n⟩ := nd_cons c L hn
    match a, b, ha, hb, e with
    | 0, 0, _, _, _ => rfl
    | 0, b + 1, _, hb, e =>
      have q : c = nth L b := e
      have w := mem_nth L b (Nat.lt_of_succ_lt_succ hb)
      rw [← q, m] at w; exact Bool.noConfusion w
    | a + 1, 0, ha, _, e =>
      have q : nth L a = c := e
      have w := mem_nth L a (Nat.lt_of_succ_lt_succ ha)
      rw [q, m] at w; exact Bool.noConfusion w
    | a + 1, b + 1, ha, hb, e =>
      exact congrArg (· + 1) (nth_inj L n a b (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) e)

/-- **Facet lemma: at least D + 1 gates.** -/
theorem facet_lemma (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat) (g0 : Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hg0 : g0 < r) (hc0 : allL (S g0) M = true)
    (huniq : ∀ g, g < r → g ≠ g0 → allL (S g) M = false) (hnc : nc (t g0) = true) :
    k + 5 ≤ r := by
  let p : Nat → Nat → Bool := fun a g => allL (S g) (rmv (nth M a) M) && !S g (nth M a) && !Nat.beq g g0
  have ex : ∀ a, a < k + 4 → exB (p a) r = true := by
    intro a ha
    obtain ⟨g, hg, hne, hA, hS⟩ := facet_gate n r k S t M g0 (nth M a) hnd hlen hlt hC hg0 hc0 huniq hnc
      (mem_nth M a (by rw [hlen]; exact ha))
    cases e : exB (p a) r
    · have z := exB_f (p a) r e g hg
      have z' : (allL (S g) (rmv (nth M a) M) && !S g (nth M a) && !Nat.beq g g0) = false := z
      rw [hA, hS, bne g g0 hne] at z'; exact Bool.noConfusion z'
    · rfl
  have spec : ∀ a, a < k + 4 → fnd (p a) r < r ∧ allL (S (fnd (p a) r)) (rmv (nth M a) M) = true
      ∧ S (fnd (p a) r) (nth M a) = false ∧ fnd (p a) r ≠ g0 := by
    intro a ha
    obtain ⟨l, q⟩ := fnd_spec (p a) r (ex a ha)
    have q' : (allL (S (fnd (p a) r)) (rmv (nth M a) M) && !S (fnd (p a) r) (nth M a) && !Nat.beq (fnd (p a) r) g0) = true := q
    refine ⟨l, ?_, ?_, ?_⟩
    · cases h : allL (S (fnd (p a) r)) (rmv (nth M a) M)
      · rw [h] at q'; exact Bool.noConfusion q'
      · rfl
    · cases h : S (fnd (p a) r) (nth M a)
      · rfl
      · rw [h, Bool.not_true, Bool.and_false, Bool.false_and] at q'; exact Bool.noConfusion q'
    · intro e
      rw [e, bself, Bool.not_true, Bool.and_false] at q'; exact Bool.noConfusion q'
  let f : Nat → Nat := fun a => cond (Nat.beq a (k + 4)) g0 (fnd (p a) r)
  have fl : ∀ a, a < k + 4 → f a = fnd (p a) r := fun a ha => by
    show cond (Nat.beq a (k + 4)) g0 (fnd (p a) r) = _
    rw [bne a (k + 4) (Nat.ne_of_lt ha)]; rfl
  have ftop : f (k + 4) = g0 := by show cond (Nat.beq (k + 4) (k + 4)) g0 _ = g0; rw [bself]; rfl
  apply LibPigeonhole.inj_le (k + 5) r f
  · intro a ha
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with
    | .inl e => rw [e, ftop]; exact hg0
    | .inr l => rw [fl a l]; exact (spec a l).1
  · intro a b ha hb e
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha), Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with
    | .inl ea, .inl eb => rw [ea, eb]
    | .inl ea, .inr lb =>
      rw [ea, ftop, fl b lb] at e; exact absurd e.symm (spec b lb).2.2.2
    | .inr la, .inl eb =>
      rw [eb, ftop, fl a la] at e; exact absurd e (spec a la).2.2.2
    | .inr la, .inr lb =>
      rw [fl a la, fl b lb] at e
      cases Nat.decEq (nth M a) (nth M b) with
      | isTrue q => exact nth_inj M hnd a b (by rw [hlen]; exact la) (by rw [hlen]; exact lb) q
      | isFalse q =>
        exfalso
        have s1 := (spec a la).2.2.1
        have s2 := allL_t _ _ (spec b lb).2.1 (nth M a) (by
          rw [mem_rmv, mem_nth M a (by rw [hlen]; exact la), bne _ _ q]; rfl)
        rw [e] at s1; rw [s1] at s2; exact Bool.noConfusion s2

end LibAccFacetLemma

#print axioms LibAccFacetLemma.mem_rmv
#print axioms LibAccFacetLemma.nd_cons
#print axioms LibAccFacetLemma.nd_rmv
#print axioms LibAccFacetLemma.rmv_nomem
#print axioms LibAccFacetLemma.len_rmv
#print axioms LibAccFacetLemma.allL_of_mem
#print axioms LibAccFacetLemma.mem_cons_rmv
#print axioms LibAccFacetLemma.facet_gate
#print axioms LibAccFacetLemma.fnd_spec
#print axioms LibAccFacetLemma.mem_nth
#print axioms LibAccFacetLemma.nth_inj
#print axioms LibAccFacetLemma.facet_lemma
