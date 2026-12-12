/-
  ym/AreaLower — T45, cycle 24 (ℤ₂, any dimension, any finite lattice): the area lower bound ⟨W_S⟩ ≥ (tanh β)^|S|.

  For a list S of plaquettes (each of length L) let W = Σ_S q (the loop bounding S, entries mod 2) and t ∈ [0, 1].
    PE, PE_zadd, evenAll_PE, G_congr   G n P depends on n only through the parities of its entries
    PE_double                          n + q + q has the parities of n
    area_G                             t^|S| · G n S ≤ G (n + Σ_S q) S
    area_base                          t^|S| · Z(S) ≤ N_W(S)
    step_c                             GKS II: adding a plaquette keeps c · Z ≤ N_W
    area_lower                         t^|S| · Z(Q ++ S) ≤ N_W(Q ++ S),  i.e. ⟨W⟩ ≥ t^|S| for every lattice Q ++ S
  So every Wilson loop that bounds a surface of |S| plaquettes has ⟨W⟩ ≥ (tanh β)^|S|, uniformly in the volume and the
  dimension — the lower half of the strong-coupling area law (the upper half is S2c).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqLower
import ym.Decouple

namespace AreaLower

open YMChain LinkIntegral GKS StrongZ2 WilsonBound PlaqLower Decouple

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def PE : List Nat → List Nat → Prop
  | [], [] => True
  | a :: n, b :: m => parity a = parity b ∧ PE n m
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem PE_refl : ∀ n : List Nat, PE n n
  | [] => trivial
  | _ :: n => ⟨rfl, PE_refl n⟩

theorem parity_congr (a b : Nat) (h : parity a = parity b) : ∀ c, parity (a + c) = parity (b + c)
  | 0 => h
  | c + 1 => by
    show (!(parity (a + c))) = (!(parity (b + c)))
    rw [parity_congr a b h c]

theorem PE_zadd : ∀ (n n' q : List Nat), PE n n' → PE (zadd n q) (zadd n' q)
  | [], [], q, _ => PE_refl q
  | _ :: _, _ :: _, [], h => h
  | a :: n, b :: n', c :: q, h => ⟨parity_congr a b h.1 c, PE_zadd n n' q h.2⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

theorem evenAll_PE : ∀ (n n' : List Nat), PE n n' → evenAll n = evenAll n'
  | [], [], _ => rfl
  | a :: n, b :: n', h => by
    show (parity a && evenAll n) = (parity b && evenAll n')
    rw [h.1, evenAll_PE n n' h.2]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem G_congr (t : R) : ∀ (P : List (List Nat)) (n n' : List Nat), PE n n' → G K t n P = G K t n' P
  | [], n, n', h => by
    show (if evenAll n = true then K.one else K.zero) = (if evenAll n' = true then K.one else K.zero)
    rw [evenAll_PE n n' h]
  | q :: P, n, n', h => by
    show K.add (G K t n P) (K.mul t (G K t (zadd n q) P)) = K.add (G K t n' P) (K.mul t (G K t (zadd n' q) P))
    rw [G_congr t P n n' h, G_congr t P (zadd n q) (zadd n' q) (PE_zadd n n' q h)]

theorem parity_double (a : Nat) : ∀ c, parity (a + c + c) = parity a
  | 0 => rfl
  | c + 1 => by
    show parity (Nat.succ (Nat.succ (a + c) + c)) = parity a
    rw [Nat.succ_add]
    show (!(!(parity (a + c + c)))) = parity a
    rw [parity_double a c]
    cases parity a <;> rfl

theorem PE_double : ∀ n q : List Nat, q.length ≤ n.length → PE (zadd (zadd n q) q) n
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _ => PE_refl _
  | a :: n, c :: q, h => ⟨parity_double a c, PE_double n q (Nat.le_of_succ_le_succ h)⟩

def sumL : List (List Nat) → List Nat
  | [] => []
  | q :: S => zadd q (sumL S)

theorem zadd_comm : ∀ n m : List Nat, zadd n m = zadd m n
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: n, b :: m => by
    show (a + b) :: zadd n m = (b + a) :: zadd m n
    rw [Nat.add_comm a b, zadd_comm n m]

theorem zadd_nil : ∀ n : List Nat, zadd n [] = n
  | [] => rfl
  | _ :: _ => rfl

theorem len_zadd_le : ∀ n m : List Nat, m.length ≤ n.length → (zadd n m).length = n.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _ => rfl
  | _ :: n, _ :: m, h => congrArg Nat.succ (len_zadd_le n m (Nat.le_of_succ_le_succ h))

theorem len_sumL (L : Nat) : ∀ S : List (List Nat), (∀ q, memL q S → q.length = L) → (sumL S).length ≤ L
  | [], _ => Nat.zero_le _
  | q :: S, hS => by
    show (zadd q (sumL S)).length ≤ L
    rw [len_zadd_le q (sumL S) (by rw [hS q (Or.inl rfl)]; exact len_sumL L S (fun r hr => hS r (Or.inr hr))),
      hS q (Or.inl rfl)]
    exact Nat.le_refl L

theorem pw_nn (t : R) (ht : O.le K.zero t) (h1 : O.le K.zero K.one) : ∀ s, O.le K.zero (pwR K t s)
  | 0 => h1
  | s + 1 => O.mul_nonneg _ _ (pw_nn t ht h1 s) ht

theorem tt_le_one (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) : O.le (K.mul t t) K.one := by
  have := O.mul_le_mul_right _ _ _ ht1 ht0
  rw [K.one_mul] at this
  exact O.le_trans _ _ _ this ht1

/-- **Area bound for surface sums.** `t^|S| · G n S ≤ G (n + Σ_S q) S`. -/
theorem area_G (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) :
    ∀ (S : List (List Nat)) (n : List Nat), (∀ q, memL q S → q.length = n.length) →
      O.le (K.mul (pwR K t S.length) (G K t n S)) (G K t (zadd n (sumL S)) S)
  | [], n, _ => by
    show O.le (K.mul K.one (G K t n [])) (G K t (zadd n []) [])
    rw [K.one_mul, zadd_nil]
    exact O.le_refl _
  | q :: S, n, hS => by
    have hq : q.length = n.length := hS q (Or.inl rfl)
    have hS' : ∀ r, memL r S → r.length = n.length := fun r hr => hS r (Or.inr hr)
    have hnq : (zadd n q).length = n.length := len_zadd_le n q (by rw [hq]; exact Nat.le_refl _)
    have hsum : (sumL S).length ≤ n.length := len_sumL n.length S hS'
    have ih1 := area_G h1 t ht0 ht1 S (zadd n q) (fun r hr => (hS' r hr).trans hnq.symm)
    have ih2 := area_G h1 t ht0 ht1 S n hS'
    rw [zadd_assoc] at ih1
    -- G (X + q) S = G (n + Σ) S
    have hX : G K t (zadd (zadd n (zadd q (sumL S))) q) S = G K t (zadd n (sumL S)) S := by
      rw [zadd_comm q (sumL S), ← zadd_assoc]
      apply G_congr
      exact PE_double (zadd n (sumL S)) q (by rw [len_zadd_le n (sumL S) hsum, hq]; exact Nat.le_refl _)
    show O.le (K.mul (K.mul (pwR K t S.length) t) (K.add (G K t n S) (K.mul t (G K t (zadd n q) S))))
      (K.add (G K t (zadd n (zadd q (sumL S))) S) (K.mul t (G K t (zadd (zadd n (zadd q (sumL S))) q) S)))
    rw [hX, K.distrib, K.add_comm (G K t (zadd n (zadd q (sumL S))) S)]
    apply O.add_le_add
    · have := O.mul_le_mul_right _ _ _ ih2 ht0
      have e1 : K.mul (K.mul (pwR K t S.length) t) (G K t n S) = K.mul (K.mul (pwR K t S.length) (G K t n S)) t := by
        rw [K.mul_assoc, K.mul_comm t, ← K.mul_assoc]
      rw [e1, K.mul_comm t]
      exact this
    · have e2 : K.mul (K.mul (pwR K t S.length) t) (K.mul t (G K t (zadd n q) S))
          = K.mul (K.mul t t) (K.mul (pwR K t S.length) (G K t (zadd n q) S)) := by
        rw [K.mul_assoc, ← K.mul_assoc t t, swap3 K]
      rw [e2]
      have hnn : O.le K.zero (K.mul (pwR K t S.length) (G K t (zadd n q) S)) :=
        O.mul_nonneg _ _ (pw_nn K O t ht0 h1 _) (G_nn K O h1 t ht0 S _)
      have a := O.mul_le_mul_right _ _ _ (tt_le_one K O t ht0 ht1) hnn
      rw [K.one_mul] at a
      exact O.le_trans _ _ _ a ih1

theorem area_base (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (S : List (List Nat)) (hS : ∀ q, memL q S → q.length = L) :
    O.le (K.mul (pwR K t S.length) (N K t L (zl L) S)) (N K t L (zadd (zl L) (sumL S)) S) := by
  have hW : (zadd (zl L) (sumL S)).length = L := by
    rw [len_zadd_le (zl L) (sumL S) (by rw [len_zl]; exact len_sumL L S hS), len_zl]
  have eZ := N_eq K t S (zl L) (fun q hq => (hS q hq).trans (len_zl L).symm)
  have eW := N_eq K t S (zadd (zl L) (sumL S)) (fun q hq => (hS q hq).trans hW.symm)
  rw [len_zl] at eZ
  rw [hW] at eW
  rw [eZ, eW]
  have a := area_G K O h1 t ht0 ht1 S (zl L) (fun q hq => (hS q hq).trans (len_zl L).symm)
  have b := O.mul_le_mul_right _ _ _ a (two_pow_nn K O h1 L)
  rw [swap3 K, K.mul_comm (pwR K (two K) L) (K.mul (pwR K t S.length) (G K t (zl L) S)),
    K.mul_comm (pwR K (two K) L)]
  exact b

theorem step_c (c : R) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (p q : List Nat) (hp : p.length = L) (hq : q.length = L) (P : List (List Nat))
    (hP : ∀ r, memL r P → r.length = L)
    (ih : O.le (K.mul c (N K t L (zl L) P)) (N K t L p P)) :
    O.le (K.mul c (N K t L (zl L) (q :: P))) (N K t L p (q :: P)) := by
  have hPE : ∀ x, memL x (mapE K t P) → x.1.length = L ∧ O.le K.zero x.2.2 ∧ O.le x.2.2 x.2.1 := fun x hx =>
    match mem_mapE K t x P hx with
    | ⟨r, hr, er⟩ => by rw [er]; exact ⟨hP r hr, ht0, ht1⟩
  have m := GKS2.monotone_plaquette K O h1 L (mapE K t P) hPE p q hp hq K.one t ht0
  -- identify the four sums
  have eN : sumK K (fun c => K.mul (mono K p c) (prodQ' K (mapE K t P) c)) (bools L) = N K t L p P :=
    sumK_ext K _ _ (fun c => by rw [prodQ'_mapE]) _
  have eZ : sumK K (prodQ' K (mapE K t P)) (bools L) = N K t L (zl L) P :=
    sumK_ext K _ _ (fun c => by rw [prodQ'_mapE, mono_zl K L c, K.one_mul]) _
  have eN' : sumK K (fun c => K.mul (K.mul (mono K p c) (prodQ' K (mapE K t P) c)) (K.add K.one (K.mul t (mono K q c)))) (bools L)
      = N K t L p (q :: P) :=
    sumK_ext K _ _ (fun c => by
      rw [prodQ'_mapE, K.mul_assoc, K.mul_comm (prodQ K K.one t P c)]; rfl) _
  have eZ' : sumK K (fun c => K.mul (prodQ' K (mapE K t P) c) (K.add K.one (K.mul t (mono K q c)))) (bools L)
      = N K t L (zl L) (q :: P) :=
    sumK_ext K _ _ (fun c => by
      rw [prodQ'_mapE, mono_zl K L c, K.one_mul, K.mul_comm]; rfl) _
  rw [eN, eZ, eN', eZ'] at m
  -- t Z Z' ≤ N Z' ≤ N' Z
  have Z1 := Z_ge_one K O h1 t ht0 L P hP
  have Z1' := Z_ge_one K O h1 t ht0 L (q :: P) (fun r hr => by
    cases hr with
    | inl e => rw [e]; exact hq
    | inr e => exact hP r e)
  have Z0 : O.le K.zero (N K t L (zl L) P) := O.le_trans _ _ _ h1 Z1
  have Z0' : O.le K.zero (N K t L (zl L) (q :: P)) := O.le_trans _ _ _ h1 Z1'
  have a1 := O.mul_le_mul_right _ _ _ ih Z0'
  have a2 := O.le_trans _ _ _ a1 m
  have e : K.mul (K.mul c (N K t L (zl L) P)) (N K t L (zl L) (q :: P))
      = K.mul (K.mul c (N K t L (zl L) (q :: P))) (N K t L (zl L) P) := by
    rw [K.mul_assoc, K.mul_comm (N K t L (zl L) P), ← K.mul_assoc]
  rw [e] at a2
  have Zne : N K t L (zl L) P ≠ K.zero := fun hz => by
    rw [hz] at Z1
    exact h10 (O.le_antisymm _ _ Z1 h1)
  exact O.pos_cancel _ _ _ Z0 Zne a2

theorem mem_app' {A : Type} (r : A) : ∀ Q S : List A, memL r (Q ++ S) → memL r Q ∨ memL r S
  | [], _, h => Or.inr h
  | _ :: Q, S, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr e =>
      cases mem_app' r Q S e with
      | inl h' => exact Or.inl (Or.inr h')
      | inr h' => exact Or.inr h'

/-- **Area lower bound**: `⟨W⟩ ≥ t^|S|` for the loop W bounding S, on every lattice Q ++ S. -/
theorem area_lower (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (L : Nat) (S : List (List Nat)) (hS : ∀ q, memL q S → q.length = L) :
    ∀ Q : List (List Nat), (∀ q, memL q Q → q.length = L) →
      O.le (K.mul (pwR K t S.length) (N K t L (zl L) (Q ++ S))) (N K t L (zadd (zl L) (sumL S)) (Q ++ S))
  | [], _ => area_base K O h1 t ht0 ht1 L S hS
  | q :: Q, hQ =>
    step_c K O (pwR K t S.length) h1 h10 t ht0 ht1 L (zadd (zl L) (sumL S)) q
      (by rw [len_zadd_le (zl L) (sumL S) (by rw [len_zl]; exact len_sumL L S hS), len_zl])
      (hQ q (Or.inl rfl)) (Q ++ S)
      (fun r hr => match mem_app' r Q S hr with
        | Or.inl h => hQ r (Or.inr h)
        | Or.inr h => hS r h)
      (area_lower h1 h10 t ht0 ht1 L S hS Q (fun r hr => hQ r (Or.inr hr)))

end AreaLower

#print axioms AreaLower.PE_refl
#print axioms AreaLower.parity_congr
#print axioms AreaLower.PE_zadd
#print axioms AreaLower.evenAll_PE
#print axioms AreaLower.G_congr
#print axioms AreaLower.parity_double
#print axioms AreaLower.PE_double
#print axioms AreaLower.zadd_comm
#print axioms AreaLower.zadd_nil
#print axioms AreaLower.len_zadd_le
#print axioms AreaLower.len_sumL
#print axioms AreaLower.pw_nn
#print axioms AreaLower.tt_le_one
#print axioms AreaLower.area_G
#print axioms AreaLower.area_base
#print axioms AreaLower.step_c
#print axioms AreaLower.mem_app'
#print axioms AreaLower.area_lower
