/-
  ym/AreaBound — T45, cycle 91 (Lad1-inst step 2): spanning surfaces have at least as many plaquettes as squares.

  Vectors over a link list (entries = multiplicities), a 0/1 mask φ on links, wsum φ v = Σ_{φ_l} v_l.
    wsum_zadd        wsum φ (u + v) = wsum φ u + wsum φ v
    wsum_even        evenAll v ⇒ wsum φ v even
    wsum_bd          wsum φ (∂A) = Σ_{p ∈ A} wsum φ p
    odd_exists       if wsum φ n is odd and n + ∂A is even, some selected plaquette has odd wsum φ
    surj_count       if every square s (a duplicate-free list) is the key of some element of A, |squares| ≤ |A|
    area_bound       if for every square s there is φ_s with wsum φ_s n odd and (wsum φ_s p odd ⇒ key p = s), then
                     every A with n + ∂A even has at least |squares| plaquettes
  With Flux.phi_plaq (cycle 92) the squares are those of an R × T rectangle: m = RT in AreaUpper.area_upper.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Flux

namespace AreaBound

open YMChain GKS StrongZ2 Closure Factor Tail InjCount Count

def wsum : List Bool → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | b :: φ, a :: v => (if b = true then a else 0) + wsum φ v

theorem wsum_nil_r : ∀ φ : List Bool, wsum φ [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem wsum_zadd : ∀ (φ : List Bool) (u v : List Nat), wsum φ (zadd u v) = wsum φ u + wsum φ v
  | [], _, _ => by show 0 = 0 + 0; rfl
  | _ :: _, [], v => by show wsum _ v = 0 + wsum _ v; rw [Nat.zero_add]
  | b :: φ, a :: u, [] => by show wsum (b :: φ) (a :: u) = wsum (b :: φ) (a :: u) + wsum (b :: φ) []; rw [wsum_nil_r]; rfl
  | b :: φ, a :: u, c :: v => by
    show (if b = true then a + c else 0) + wsum φ (zadd u v)
      = (if b = true then a else 0) + wsum φ u + ((if b = true then c else 0) + wsum φ v)
    rw [wsum_zadd φ u v]
    cases b
    · show 0 + (wsum φ u + wsum φ v) = 0 + wsum φ u + (0 + wsum φ v); rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    · show a + c + (wsum φ u + wsum φ v) = a + wsum φ u + (c + wsum φ v)
      rw [Nat.add_assoc, ← Nat.add_assoc c, Nat.add_comm c (wsum φ u), Nat.add_assoc, ← Nat.add_assoc a]

theorem parity_add (a b : Nat) : parity (a + b) = (parity a == parity b) := by
  induction b with
  | zero => show parity a = (parity a == true); cases parity a <;> rfl
  | succ b ih => show (!parity (a + b)) = (parity a == !parity b); rw [ih]; cases parity a <;> cases parity b <;> rfl

theorem wsum_even : ∀ (φ : List Bool) (v : List Nat), evenAll v = true → parity (wsum φ v) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: φ, a :: v, h => by
    have h' : (parity a && evenAll v) = true := h
    have ha : parity a = true := by
      cases e : parity a with
      | true => rfl
      | false => rw [e, Bool.false_and] at h'; exact Bool.noConfusion h'
    have hv : evenAll v = true := by rw [ha] at h'; exact h'
    show parity ((if b = true then a else 0) + wsum φ v) = true
    rw [parity_add, wsum_even φ v hv]
    cases b
    · rfl
    · show (parity a == true) = true; rw [ha]; rfl

/-- the φ-sums of the selected plaquettes -/
def selSum (φ : List Bool) : List (List Nat) → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | q :: P, true :: A => wsum φ q + selSum φ P A
  | _ :: P, false :: A => selSum φ P A

theorem wsum_bd (φ : List Bool) : ∀ (P : List (List Nat)) (A : List Bool), wsum φ (bdS P A) = selSum φ P A
  | [], _ => wsum_nil_r φ
  | _ :: _, [] => wsum_nil_r φ
  | q :: P, true :: A => by show wsum φ (zadd q (bdS P A)) = _; rw [wsum_zadd, wsum_bd φ P A]; rfl
  | _ :: P, false :: A => wsum_bd φ P A

theorem selSum_even (φ : List Bool) : ∀ (P : List (List Nat)) (A : List Bool),
    (∀ i, i < P.length → Seeds.nthB A i = true → parity (wsum φ (Seeds.nthL P i)) = true) → parity (selSum φ P A) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | q :: P, true :: A, h => by
    show parity (wsum φ q + selSum φ P A) = true
    have h0 : parity (wsum φ q) = true := h 0 (Nat.succ_pos _) rfl
    rw [parity_add, h0,
      selSum_even φ P A (fun i hi ha => h (i + 1) (Nat.succ_lt_succ hi) ha)]
    rfl
  | _ :: P, false :: A, h => selSum_even φ P A (fun i hi ha => h (i + 1) (Nat.succ_lt_succ hi) ha)

/-- **An odd flux through the loop forces an odd plaquette.** -/
theorem odd_exists (φ : List Bool) (n : List Nat) (P : List (List Nat)) (A : List Bool)
    (hn : parity (wsum φ n) = false) (hev : evenAll (zadd n (bdS P A)) = true) :
    ∃ i, i < P.length ∧ Seeds.nthB A i = true ∧ parity (wsum φ (Seeds.nthL P i)) = false := by
  have h := wsum_even φ _ hev
  rw [wsum_zadd, parity_add, hn, wsum_bd] at h
  -- (false == parity selSum) = true ⇒ selSum odd
  have hs : parity (selSum φ P A) = false := by
    cases e : parity (selSum φ P A)
    · rfl
    · rw [e] at h; exact absurd h (by decide)
  -- contrapositive of selSum_even, done constructively by induction
  revert hs
  clear h hev hn
  induction P generalizing A with
  | nil => intro hs; exact Bool.noConfusion (show true = false from hs)
  | cons q P ih =>
    cases A with
    | nil => intro hs; exact Bool.noConfusion (show true = false from hs)
    | cons a A =>
      cases a with
      | false =>
        intro hs
        obtain ⟨i, hi, h1, h2⟩ := ih A hs
        exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
      | true =>
        intro hs
        have hs' : parity (wsum φ q + selSum φ P A) = false := hs
        rw [parity_add] at hs'
        cases e1 : parity (wsum φ q) with
        | false => exact ⟨0, Nat.succ_pos _, rfl, e1⟩
        | true =>
          rw [e1] at hs'
          have h3 : parity (selSum φ P A) = false := by
            cases e2 : parity (selSum φ P A)
            · rfl
            · rw [e2] at hs'; exact absurd hs' (by decide)
          obtain ⟨i, hi, h1, h2⟩ := ih A h3
          exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩

theorem mem_of_erase {β : Type} [DecidableEq β] (b x : β) : ∀ l : List β, memL x (eraseL b l) → memL x l
  | [], h => h
  | c :: l, h => by
    have h' : memL x (if c = b then l else c :: eraseL b l) := h
    by_cases e : c = b
    · rw [MaskSum.ip e] at h'; exact Or.inr h'
    · rw [MaskSum.ineg e] at h'
      cases h' with
      | inl h'' => exact Or.inl h''
      | inr h'' => exact Or.inr (mem_of_erase b x l h'')

theorem nodup_erase {β : Type} [DecidableEq β] (b : β) : ∀ l : List β, nodupL l → nodupL (eraseL b l)
  | [], _ => trivial
  | c :: l, h => by
    show nodupL (if c = b then l else c :: eraseL b l)
    by_cases e : c = b
    · rw [MaskSum.ip e]; exact h.2
    · rw [MaskSum.ineg e]; exact ⟨fun hm => h.1 (mem_of_erase b c l hm), nodup_erase b l h.2⟩

theorem len_erase_le {β : Type} [DecidableEq β] (b : β) : ∀ l : List β, l.length ≤ (eraseL b l).length + 1
  | [] => Nat.zero_le _
  | c :: l => by
    show l.length + 1 ≤ (if c = b then l else c :: eraseL b l).length + 1
    by_cases e : c = b
    · rw [MaskSum.ip e]; exact Nat.le_refl _
    · rw [MaskSum.ineg e]; exact Nat.succ_le_succ (len_erase_le b l)

/-- **Surjection counting.** -/
theorem surj_count {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (D : List α) (S : List β), nodupL S → (∀ s, memL s S → ∃ d, memL d D ∧ f d = s) → S.length ≤ D.length
  | [], [], _, _ => Nat.le_refl 0
  | [], s :: _, _, h => by obtain ⟨d, hd, _⟩ := h s (Or.inl rfl); exact hd.elim
  | d :: D, S, hS, h => by
    have ih := surj_count f D (eraseL (f d) S) (nodup_erase (f d) S hS) (fun s hs => by
      have hsS := mem_of_erase (f d) s S hs
      obtain ⟨d', hd', e⟩ := h s hsS
      cases hd' with
      | inl e' =>
        -- s = f d, but erased: contradiction with nodup
        exfalso
        rw [e'] at e
        rw [← e] at hs
        -- f d ∈ eraseL (f d) S impossible for duplicate-free S
        have nd := nodup_erase (f d) S hS
        exact (erase_not_mem (f d) S hS) hs
      | inr hd'' => exact ⟨d', hd'', e⟩)
    exact Nat.le_trans (len_erase_le (f d) S) (Nat.succ_le_succ ih)
where
  erase_not_mem (b : β) : ∀ l : List β, nodupL l → ¬ memL b (eraseL b l)
    | [], _, h => h
    | c :: l, hl, h => by
      have h' : memL b (if c = b then l else c :: eraseL b l) := h
      by_cases e : c = b
      · rw [MaskSum.ip e] at h'; rw [← e] at h'; exact hl.1 h'
      · rw [MaskSum.ineg e] at h'
        cases h' with
        | inl h'' => exact e h''.symm
        | inr h'' => exact erase_not_mem b l hl.2 h''

/-- indices of the selected plaquettes, offset by k -/
def selI : List Bool → Nat → List Nat
  | [], _ => []
  | true :: A, k => k :: selI A (k + 1)
  | false :: A, k => selI A (k + 1)

theorem len_selI : ∀ (A : List Bool) (k : Nat), (selI A k).length = cnt A
  | [], _ => rfl
  | true :: A, k => by show (selI A (k + 1)).length + 1 = cnt A + 1; rw [len_selI A (k + 1)]
  | false :: A, k => len_selI A (k + 1)

theorem mem_selI : ∀ (A : List Bool) (k i : Nat), Seeds.nthB A i = true → memL (k + i) (selI A k)
  | [], _, _, h => Bool.noConfusion h
  | true :: _, _, 0, _ => Or.inl rfl
  | true :: A, k, i + 1, h => by
    have := mem_selI A (k + 1) i h
    rw [Nat.succ_add] at this
    exact Or.inr this
  | false :: _, _, 0, h => Bool.noConfusion h
  | false :: A, k, i + 1, h => by
    have := mem_selI A (k + 1) i h
    rw [Nat.succ_add] at this
    exact this

/-- **Area bound.** If for each square s an odd flux φ_s through the loop n is carried only by plaquettes keyed s,
  every surface A with n + ∂A even has at least as many plaquettes as there are squares. -/
theorem area_bound {β : Type} [DecidableEq β] (key : Nat → β) (S : List β) (hS : nodupL S)
    (n : List Nat) (P : List (List Nat)) (A : List Bool) (hev : evenAll (zadd n (bdS P A)) = true)
    (φ : β → List Bool) (hodd : ∀ s, memL s S → parity (wsum (φ s) n) = false)
    (hdet : ∀ s i, memL s S → i < P.length → parity (wsum (φ s) (Seeds.nthL P i)) = false → key i = s) :
    S.length ≤ cnt A := by
  rw [← len_selI A 0]
  refine surj_count key (selI A 0) S hS (fun s hs => ?_)
  obtain ⟨i, hi, ha, hp⟩ := odd_exists (φ s) n P A (hodd s hs) hev
  have hm := mem_selI A 0 i ha
  rw [Nat.zero_add] at hm
  exact ⟨i, hm, hdet s i hs hi hp⟩

end AreaBound

#print axioms AreaBound.wsum_zadd
#print axioms AreaBound.wsum_even
#print axioms AreaBound.odd_exists
#print axioms AreaBound.surj_count
#print axioms AreaBound.area_bound
