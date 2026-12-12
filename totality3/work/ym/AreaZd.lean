/-
  ym/AreaZd — T45, cycle 92 (Lad1-inst step 3): the area lower bound for surfaces on Z^d.

  Links LL (duplicate-free, containing every link of every plaquette of Pn), valid plaquettes Pn, plaquette vectors
  vec LL p. For the flux mask LL.map (phi i j):
    cnt_sub          counting a predicate supported on a sublist Q (duplicate-free) of LL is counting it on Q
    wsum_vec_par     parity of the flux through vec LL p = parity of Flux.cnt4 i j p (the four links of p)
    area_Zd          if S is a duplicate-free list of squares (i, j) and the loop vector n has odd flux through every
                     square of S, then every plaquette set A with n + ∂A even has at least |S| plaquettes.
  This is the hypothesis hm of AreaUpper.area_upper on Z^d with m = |S| (for an R × T rectangle, |S| = RT once the
  rectangle's flux is checked, next cycle).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaBound

namespace AreaZd

open YMChain GKS Count StrongZ2 Closure Factor Tail InjCount ZdLinks ZdDegree Degree AreaBound Flux

theorem mem_of_erase' {β : Type} [DecidableEq β] (b x : β) : ∀ l : List β, memL x (eraseL b l) → memL x l :=
  AreaBound.mem_of_erase b x

theorem not_mem_erase {β : Type} [DecidableEq β] (b : β) : ∀ l : List β, nodupL l → ¬ memL b (eraseL b l) :=
  AreaBound.surj_count.erase_not_mem b

theorem cnt_erase {β : Type} [DecidableEq β] (F : β → Bool) (b : β) : ∀ l : List β, memL b l →
    cnt (l.map F) = cnt ((eraseL b l).map F) + b2n (F b)
  | [], h => h.elim
  | c :: l, h => by
    show cnt (F c :: l.map F) = cnt ((if c = b then l else c :: eraseL b l).map F) + b2n (F b)
    by_cases e : c = b
    · rw [MaskSum.ip e, e]
      cases F b
      · rfl
      · rfl
    · rw [MaskSum.ineg e]
      have hl : memL b l := by
        cases h with
        | inl h' => exact absurd h'.symm e
        | inr h' => exact h'
      have ih := cnt_erase F b l hl
      show cnt (F c :: l.map F) = cnt (F c :: (eraseL b l).map F) + b2n (F b)
      cases F c
      · exact ih
      · show cnt (l.map F) + 1 = cnt ((eraseL b l).map F) + 1 + b2n (F b)
        rw [ih, Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 (b2n (F b))]

def memB {β : Type} [DecidableEq β] (b : β) : List β → Bool
  | [] => false
  | c :: l => decide (b = c) || memB b l

theorem memB_t {β : Type} [DecidableEq β] (b : β) : ∀ l : List β, memB b l = true → memL b l
  | [], h => Bool.noConfusion h
  | c :: l, h => by
    cases e : decide (b = c) with
    | true => exact Or.inl (of_decide_eq_true e)
    | false =>
      have h2 : (decide (b = c) || memB b l) = true := h
      rw [e, Bool.false_or] at h2
      exact Or.inr (memB_t b l h2)

theorem memB_f {β : Type} [DecidableEq β] (b : β) : ∀ l : List β, memB b l = false → ¬ memL b l
  | [], _, hm => hm
  | c :: l, h, hm => by
    cases e : decide (b = c) with
    | true =>
      have h2 : (decide (b = c) || memB b l) = false := h
      rw [e, Bool.true_or] at h2
      exact Bool.noConfusion h2
    | false =>
      have h' : (decide (b = c) || memB b l) = false := h
      rw [e, Bool.false_or] at h'
      cases hm with
      | inl x => rw [decide_eq_true x] at e; exact Bool.noConfusion e
      | inr x => exact memB_f b l h' x

/-- **Counting on a support.** -/
theorem cnt_sub {β : Type} [DecidableEq β] (F : β → Bool) : ∀ (LL : List β), nodupL LL → ∀ Q : List β, nodupL Q →
    (∀ l, memL l Q → memL l LL) → (∀ l, memL l LL → F l = true → memL l Q) → cnt (LL.map F) = cnt (Q.map F)
  | [], _, [], _, _, _ => rfl
  | [], _, q :: _, _, hQ, _ => (hQ q (Or.inl rfl)).elim
  | l :: LL, hLL, Q, hQn, hQ, hF => by
    cases hmb : memB l Q with
    | true =>
      have hm := memB_t l Q hmb
      rw [cnt_erase F l Q hm]
      have ih := cnt_sub F LL hLL.2 (eraseL l Q) (AreaBound.nodup_erase l Q hQn)
        (fun x hx => by
          have hxQ := mem_of_erase' l x Q hx
          cases hQ x hxQ with
          | inl e => rw [e] at hx; exact absurd hx (not_mem_erase l Q hQn)
          | inr h => exact h)
        (fun x hx hFx => mem_erase l x (fun e => by rw [e] at hx; exact hLL.1 hx) Q (hF x (Or.inr hx) hFx))
      show cnt (F l :: LL.map F) = _
      rw [← ih]
      cases F l
      · rfl
      · rfl
    | false =>
      have hm := memB_f l Q hmb
      have hFl : F l = false := by
        cases e : F l with
        | false => rfl
        | true => exact absurd (hF l (Or.inl rfl) e) hm
      have ih := cnt_sub F LL hLL.2 Q hQn
        (fun x hx => by
          cases hQ x hx with
          | inl e => rw [e] at hx; exact absurd hx hm
          | inr h => exact h)
        (fun x hx hFx => hF x (Or.inr hx) hFx)
      show cnt (F l :: LL.map F) = _
      rw [hFl]; exact ih

theorem wsum_map_vec (φ : Lk → Bool) (p : Pq) : ∀ LL : List Lk,
    wsum (LL.map φ) (vec LL p) = cnt (LL.map (fun l => φ l && linkIn l p))
  | [] => rfl
  | l :: LL => by
    show (if φ l = true then (if linkIn l p = true then 1 else 0) else 0) + wsum (LL.map φ) (vec LL p)
      = cnt ((φ l && linkIn l p) :: LL.map (fun l => φ l && linkIn l p))
    rw [wsum_map_vec φ p LL]
    cases φ l <;> cases linkIn l p
    · exact Nat.zero_add _
    · exact Nat.zero_add _
    · exact Nat.zero_add _
    · exact Nat.add_comm _ _

theorem cnt4_list (a b c d : Bool) : cnt [a, b, c, d] = b2n a + b2n b + b2n c + b2n d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def four (p : Pq) : List Lk := [(p.1, p.2.1), (shf p.1 p.2.1, p.2.2), (shf p.1 p.2.2, p.2.1), (p.1, p.2.2)]

theorem ne_snd {x y : List Nat} {a b : Nat} (h : a ≠ b) : (x, a) ≠ (y, b) := fun e => h (congrArg Prod.snd e)

theorem ne_fst {x y : List Nat} {a : Nat} (h : x ≠ y) : (x, a) ≠ (y, a) := fun e => h (congrArg Prod.fst e)

theorem nodup_four (d : Nat) (p : Pq) (hp : valid d p) : nodupL (four p) := by
  obtain ⟨y, a, b⟩ := p
  have hab : a ≠ b := Nat.ne_of_lt hp.2.1
  have hb : b < y.length := by rw [hp.1]; exact hp.2.2
  have ha : a < y.length := Nat.lt_trans hp.2.1 hb
  have n13 : (y, a) ≠ (shf y b, a) := ne_fst (fun e => shf_ne y b hb e.symm)
  have n24 : (shf y a, b) ≠ (y, b) := ne_fst (shf_ne y a ha)
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro h
    rcases h with h | h | h | h
    · exact ne_snd hab h
    · exact n13 h
    · exact ne_snd hab h
    · exact h.elim
  · intro h
    rcases h with h | h | h
    · exact ne_snd (fun e => hab e.symm) h
    · exact n24 h
    · exact h.elim
  · intro h
    rcases h with h | h
    · exact ne_snd hab h
    · exact h.elim
  · exact fun h => h.elim

theorem linkIn_four (p : Pq) (l : Lk) (h : linkIn l p = true) : memL l (four p) := by
  have c := of_decide_eq_true h
  rcases c with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))

/-- **Flux parity through a plaquette vector.** -/
theorem wsum_vec_par (d : Nat) (LL : List Lk) (hLL : nodupL LL) (p : Pq) (hp : valid d p)
    (hcov : ∀ l, linkIn l p = true → memL l LL) (i j : Nat) :
    parity (wsum (LL.map (phi i j)) (vec LL p)) = parity (cnt4 i j p) := by
  rw [wsum_map_vec]
  have hin : ∀ l, memL l (four p) → linkIn l p = true := fun l hl => by
    rcases hl with e | e | e | e | e
    · rw [e]; exact decide_eq_true (Or.inl rfl)
    · rw [e]; exact decide_eq_true (Or.inr (Or.inl rfl))
    · rw [e]; exact decide_eq_true (Or.inr (Or.inr (Or.inl rfl)))
    · rw [e]; exact decide_eq_true (Or.inr (Or.inr (Or.inr rfl)))
    · exact e.elim
  rw [cnt_sub (fun l => phi i j l && linkIn l p) LL hLL (four p) (nodup_four d p hp)
    (fun l hl => hcov l (hin l hl))
    (fun l _ hF => linkIn_four p l (by
      cases e : linkIn l p with
      | true => rfl
      | false => rw [e, Bool.and_false] at hF; exact hF))]
  obtain ⟨y, a, b⟩ := p
  show parity (cnt [phi i j (y, a) && linkIn (y, a) (y, a, b), phi i j (shf y a, b) && linkIn (shf y a, b) (y, a, b),
    phi i j (shf y b, a) && linkIn (shf y b, a) (y, a, b), phi i j (y, b) && linkIn (y, b) (y, a, b)]) = _
  rw [hin _ (Or.inl rfl), hin _ (Or.inr (Or.inl rfl)), hin _ (Or.inr (Or.inr (Or.inl rfl))),
    hin _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Bool.and_true, Bool.and_true, Bool.and_true, Bool.and_true,
    cnt4_list]
  rfl

def nthP : List Pq → Nat → Pq
  | [], _ => ([], 0, 0)
  | p :: _, 0 => p
  | _ :: P, k + 1 => nthP P k

theorem nthP_map (LL : List Lk) : ∀ (Pn : List Pq) (i : Nat), i < (Pn.map (vec LL)).length →
    Seeds.nthL (Pn.map (vec LL)) i = vec LL (nthP Pn i) ∧ memL (nthP Pn i) Pn
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => ⟨rfl, Or.inl rfl⟩
  | _ :: Pn, i + 1, h => by
    have ih := nthP_map LL Pn i (Nat.lt_of_succ_lt_succ h)
    exact ⟨ih.1, Or.inr ih.2⟩

def sqKey (Pn : List Pq) (i : Nat) : Nat × Nat := (nthN (nthP Pn i).1 0, nthN (nthP Pn i).1 1)

/-- **Area bound on Z^d.** -/
theorem area_Zd (d : Nat) (LL : List Lk) (hLL : nodupL LL) (Pn : List Pq)
    (hv : ∀ p, memL p Pn → valid d p) (hcov : ∀ p, memL p Pn → ∀ l, linkIn l p = true → memL l LL)
    (n : List Nat) (S : List (Nat × Nat)) (hS : nodupL S)
    (hodd : ∀ s, memL s S → parity (wsum (LL.map (phi s.1 s.2)) n) = false)
    (A : List Bool) (hev : evenAll (zadd n (bdS (Pn.map (vec LL)) A)) = true) :
    S.length ≤ cnt A := by
  refine area_bound (sqKey Pn) S hS n (Pn.map (vec LL)) A hev (fun s => LL.map (phi s.1 s.2)) hodd ?_
  intro s i _ hi hp
  obtain ⟨e, hm⟩ := nthP_map LL Pn i hi
  rw [e] at hp
  have hvp := hv _ hm
  rw [wsum_vec_par d LL hLL _ hvp (hcov _ hm) s.1 s.2] at hp
  show (nthN (nthP Pn i).1 0, nthN (nthP Pn i).1 1) = s
  revert hp hvp
  generalize nthP Pn i = p
  intro hp hvp
  obtain ⟨y, a, b⟩ := p
  have hb : b < y.length := by rw [hvp.1]; exact hvp.2.2
  rw [phi_plaq s.1 s.2 y a b hvp.2.1 hb] at hp
  have c : a = 0 ∧ b = 1 ∧ nthN y 0 = s.1 ∧ nthN y 1 = s.2 := by
    cases e2 : decide (a = 0 ∧ b = 1 ∧ nthN y 0 = s.1 ∧ nthN y 1 = s.2) with
    | true => exact of_decide_eq_true e2
    | false => rw [e2] at hp; exact Bool.noConfusion hp
  show (nthN y 0, nthN y 1) = s
  rw [c.2.2.1, c.2.2.2]

end AreaZd

#print axioms AreaZd.cnt_sub
#print axioms AreaZd.wsum_vec_par
#print axioms AreaZd.area_Zd
