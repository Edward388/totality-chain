/-
  ym/GaussPoly — T45, H0 step 2: the Gaussian functional on polynomials and its uniqueness.

  A polynomial in n variables over a commutative ring is a list of terms (c, α) (coefficient, exponent list of length n).
    Gp p = Σ c · G(x^α)                     linear functional (Gp_app)
    xi i p, dP i p                          multiplication by x_i, partial derivative ∂_i (termwise)
    Gp_ibp                                  Gp(x_i p) = Gp(∂_i p)
    unique_mono                             any Λ, additive on term lists, homogeneous on single terms, with Λ(1) = 1 and
                                            Λ(x_i p) = Λ(∂_i p), equals G on every monomial (induction on the degree)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Gauss

namespace GaussPoly

open SU2Char Gauss

variable {R : Type} (K : DetChain.CRing R)

abbrev Term (R : Type) := R × List Nat

def Gp : List (Term R) → R
  | [] => K.zero
  | t :: p => K.add (K.mul t.1 (cN K (GM t.2))) (Gp p)

theorem Gp_app : ∀ p q : List (Term R), Gp K (p ++ q) = K.add (Gp K p) (Gp K q)
  | [], q => (K.zero_add _).symm
  | t :: p, q => by
    show K.add _ (Gp K (p ++ q)) = K.add (K.add _ (Gp K p)) (Gp K q)
    rw [Gp_app p q]; lib_ring

def xi (i : Nat) (p : List (Term R)) : List (Term R) := p.map (fun t => (t.1, incAt i t.2))

def dP (i : Nat) (p : List (Term R)) : List (Term R) := p.map (fun t => (K.mul t.1 (cN K (nthE i t.2)), decAt i t.2))

/-- every term has at least i+1 variables -/
def Wide (i : Nat) : List (Term R) → Prop
  | [] => True
  | t :: p => i < t.2.length ∧ Wide i p

/-- **Integration by parts.** -/
theorem Gp_ibp (i : Nat) : ∀ p : List (Term R), Wide i p → Gp K (xi i p) = Gp K (dP K i p)
  | [], _ => rfl
  | t :: p, h => by
    show K.add (K.mul t.1 (cN K (GM (incAt i t.2)))) (Gp K (xi i p))
      = K.add (K.mul (K.mul t.1 (cN K (nthE i t.2))) (cN K (GM (decAt i t.2)))) (Gp K (dP K i p))
    rw [Gp_ibp i p h.2, G_ibp i t.2 h.1, SU2CharExp.cN_mul, K.mul_assoc]

def sumL : List Nat → Nat
  | [] => 0
  | a :: α => a + sumL α

theorem len_decAt : ∀ (i : Nat) (α : List Nat), (decAt i α).length = α.length
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: α => congrArg Nat.succ (len_decAt i α)

theorem incAt_decAt : ∀ (i : Nat) (α : List Nat), 1 ≤ nthE i α → incAt i (decAt i α) = α
  | 0, [], h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero 0)
  | 0, a :: α, h => by
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ a => rfl
  | i + 1, a :: α, h => by
    show a :: incAt i (decAt i α) = a :: α
    rw [incAt_decAt i α h]

theorem sum_decAt : ∀ (i : Nat) (α : List Nat), 1 ≤ nthE i α → sumL (decAt i α) + 1 = sumL α
  | 0, [], h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero 0)
  | 0, a :: α, h => by
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ a => show a + sumL α + 1 = a + 1 + sumL α; lib_nat
  | i + 1, a :: α, h => by
    show a + sumL (decAt i α) + 1 = a + sumL α
    rw [Nat.add_assoc, sum_decAt i α h]

theorem exists_pos : ∀ α : List Nat, 1 ≤ sumL α → ∃ i, i < α.length ∧ 1 ≤ nthE i α
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | a :: α, h => by
    cases a with
    | succ a => exact ⟨0, Nat.succ_pos _, Nat.succ_le_succ (Nat.zero_le a)⟩
    | zero =>
      have h' : 1 ≤ sumL α := by
        have : sumL (0 :: α) = sumL α := Nat.zero_add _
        rw [this] at h; exact h
      obtain ⟨i, hi, hp⟩ := exists_pos α h'
      exact ⟨i + 1, Nat.succ_lt_succ hi, hp⟩

def zerosL : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zerosL n

theorem zero_sum : ∀ α : List Nat, sumL α = 0 → α = zerosL α.length
  | [], _ => rfl
  | a :: α, h => by
    cases a with
    | succ a => exact absurd h (by show a + 1 + sumL α ≠ 0; intro e; exact Nat.noConfusion (show (a + sumL α) + 1 = 0 by rw [← e]; lib_nat))
    | zero =>
      have h' : sumL α = 0 := by have : sumL (0 :: α) = sumL α := Nat.zero_add _; rw [← this]; exact h
      show 0 :: α = 0 :: zerosL α.length
      rw [← zero_sum α h']

theorem GM_zeros : ∀ n, GM (zerosL n) = 1
  | 0 => rfl
  | n + 1 => by show gm 0 * GM (zerosL n) = 1; rw [GM_zeros n]; rfl

/-- **Uniqueness of the Gaussian functional on monomials.** -/
theorem unique_mono (Λ : List (Term R) → R) (n : Nat)
    (hlin : ∀ (c : R) (α : List Nat), Λ [(c, α)] = K.mul c (Λ [(K.one, α)]))
    (hone : Λ [(K.one, zerosL n)] = K.one)
    (hibp : ∀ (i : Nat) (β : List Nat), i < n → β.length = n → Λ (xi i [(K.one, β)]) = Λ (dP K i [(K.one, β)])) :
    ∀ d (α : List Nat), α.length = n → sumL α ≤ d → Λ [(K.one, α)] = cN K (GM α) := by
  intro d
  induction d with
  | zero =>
    intro α hl hs
    have h0 : sumL α = 0 := Nat.le_antisymm hs (Nat.zero_le _)
    rw [zero_sum α h0, hl, hone, GM_zeros]; exact (SU2CharExp.cN_one K).symm
  | succ d ih =>
    intro α hl hs
    cases Nat.lt_or_ge (sumL α) 1 with
    | inl h0 =>
      have h0' : sumL α = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le _)
      exact ih α hl (by rw [h0']; exact Nat.zero_le _)
    | inr hpos =>
      obtain ⟨i, hi, hp⟩ := exists_pos α hpos
      let β := decAt i α
      have eα : incAt i β = α := incAt_decAt i α hp
      have hβl : β.length = n := (len_decAt i α).trans hl
      have hsb : sumL β + 1 = sumL α := sum_decAt i α hp
      have step : Λ [(K.one, α)] = Λ [(K.mul K.one (cN K (nthE i β)), decAt i β)] := by
        have := hibp i β (by rw [← hl]; exact hi) hβl
        rw [← eα]; exact this
      rw [step, hlin, K.one_mul]
      have gib := G_ibp i β (by rw [hβl, ← hl]; exact hi)
      rw [eα] at gib
      rw [gib, SU2CharExp.cN_mul]
      cases Nat.lt_or_ge (nthE i β) 1 with
      | inl hz =>
        have z : nthE i β = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hz) (Nat.zero_le _)
        rw [z, show cN K 0 = K.zero from rfl, K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm K.zero, DetChain.mul_zero]
      | inr hb =>
        have hsc : sumL (decAt i β) + 1 = sumL β := sum_decAt i β hb
        rw [ih (decAt i β) ((len_decAt i β).trans hβl) (by
          have : sumL (decAt i β) + 1 + 1 = sumL α := by rw [hsc, hsb]
          have h2 : sumL (decAt i β) + 2 ≤ d + 1 := by rw [show sumL (decAt i β) + 2 = sumL (decAt i β) + 1 + 1 from rfl, this]; exact hs
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_succ _)) h2))]

/-! ### products and the Leibniz rule -/

def addE : List Nat → List Nat → List Nat
  | [], β => β
  | a :: α, [] => a :: α
  | a :: α, b :: β => (a + b) :: addE α β

theorem nth_addE : ∀ (j : Nat) (α β : List Nat), nthE j (addE α β) = nthE j α + nthE j β
  | 0, [], [] => rfl
  | _ + 1, [], [] => rfl
  | 0, [], _ :: _ => (Nat.zero_add _).symm
  | _ + 1, [], _ :: _ => (Nat.zero_add _).symm
  | 0, _ :: _, [] => rfl
  | _ + 1, _ :: _, [] => rfl
  | 0, _ :: _, _ :: _ => rfl
  | j + 1, _ :: α, _ :: β => nth_addE j α β

theorem dec_addE_l : ∀ (j : Nat) (α β : List Nat), 1 ≤ nthE j α → decAt j (addE α β) = addE (decAt j α) β
  | 0, [], _, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero 0)
  | 0, a :: α, [], h => rfl
  | j + 1, a :: α, [], h => rfl
  | 0, a :: α, b :: β, h => by
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ a => show (a + 1 + b - 1) :: _ = (a + b) :: _; rw [show a + 1 + b = a + b + 1 by lib_nat]; rfl
  | j + 1, a :: α, b :: β, h => by
    show (a + b) :: decAt j (addE α β) = (a + b) :: addE (decAt j α) β
    rw [dec_addE_l j α β h]

theorem dec_addE_r : ∀ (j : Nat) (α β : List Nat), 1 ≤ nthE j β → decAt j (addE α β) = addE α (decAt j β)
  | 0, _, [], h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _, [], h => absurd h (Nat.not_succ_le_zero 0)
  | 0, [], b :: β, h => rfl
  | j + 1, [], b :: β, h => rfl
  | 0, a :: α, b :: β, h => by
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ b => show (a + (b + 1) - 1) :: _ = (a + b) :: _; rw [show a + (b + 1) = a + b + 1 by lib_nat]; rfl
  | j + 1, a :: α, b :: β, h => by
    show (a + b) :: decAt j (addE α β) = (a + b) :: addE α (decAt j β)
    rw [dec_addE_r j α β h]

def mulT (t s : Term R) : Term R := (K.mul t.1 s.1, addE t.2 s.2)

def mulP : List (Term R) → List (Term R) → List (Term R)
  | [], _ => []
  | t :: A, B => B.map (mulT K t) ++ mulP A B

theorem Gp_map_mulT (t : Term R) (f : Term R → Term R) : ∀ B : List (Term R),
    Gp K (B.map f) = Gp K (B.map f) := fun _ => rfl

theorem Gp_mulP_cons (t : Term R) (A B : List (Term R)) : Gp K (mulP K (t :: A) B) = K.add (Gp K (B.map (mulT K t))) (Gp K (mulP K A B)) :=
  Gp_app K _ _

/-- Leibniz for a pair of terms, at the level of Gp -/
theorem leib_TT (j : Nat) (t s : Term R) :
    Gp K (dP K j [mulT K t s]) = K.add (Gp K [mulT K (K.mul t.1 (cN K (nthE j t.2)), decAt j t.2) s])
      (Gp K [mulT K t (K.mul s.1 (cN K (nthE j s.2)), decAt j s.2)]) := by
  obtain ⟨c, α⟩ := t
  obtain ⟨d, β⟩ := s
  show K.add (K.mul (K.mul (K.mul c d) (cN K (nthE j (addE α β)))) (cN K (GM (decAt j (addE α β))))) K.zero
    = K.add (K.add (K.mul (K.mul (K.mul c (cN K (nthE j α))) d) (cN K (GM (addE (decAt j α) β)))) K.zero)
        (K.add (K.mul (K.mul c (K.mul d (cN K (nthE j β)))) (cN K (GM (addE α (decAt j β))))) K.zero)
  rw [nth_addE, cN_add]
  cases Nat.lt_or_ge (nthE j α) 1 with
  | inl ha =>
    have za : nthE j α = 0 := Nat.le_antisymm (Nat.le_of_lt_succ ha) (Nat.zero_le _)
    rw [za]
    cases Nat.lt_or_ge (nthE j β) 1 with
    | inl hb =>
      have zb : nthE j β = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.zero_le _)
      rw [zb]; show K.add (K.mul (K.mul (K.mul c d) (K.add K.zero K.zero)) _) K.zero
        = K.add (K.add (K.mul (K.mul (K.mul c K.zero) d) _) K.zero) (K.add (K.mul (K.mul c (K.mul d K.zero)) _) K.zero)
      lib_ring
    | inr hb =>
      rw [← dec_addE_r j α β hb]
      show K.add (K.mul (K.mul (K.mul c d) (K.add K.zero (cN K (nthE j β)))) _) K.zero
        = K.add (K.add (K.mul (K.mul (K.mul c K.zero) d) _) K.zero) (K.add (K.mul (K.mul c (K.mul d (cN K (nthE j β)))) _) K.zero)
      lib_ring
  | inr ha =>
    cases Nat.lt_or_ge (nthE j β) 1 with
    | inl hb =>
      have zb : nthE j β = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.zero_le _)
      rw [zb, ← dec_addE_l j α β ha]
      show K.add (K.mul (K.mul (K.mul c d) (K.add (cN K (nthE j α)) K.zero)) _) K.zero
        = K.add (K.add (K.mul (K.mul (K.mul c (cN K (nthE j α))) d) _) K.zero) (K.add (K.mul (K.mul c (K.mul d K.zero)) _) K.zero)
      lib_ring
    | inr hb =>
      rw [← dec_addE_l j α β ha, ← dec_addE_r j α β hb]
      lib_ring

theorem Gp_cons' (x : Term R) (L : List (Term R)) : Gp K (x :: L) = K.add (Gp K [x]) (Gp K L) := by
  show K.add _ (Gp K L) = K.add (K.add _ K.zero) (Gp K L); rw [DetChain.add_zero']

theorem dP_app (j : Nat) (L1 L2 : List (Term R)) : dP K j (L1 ++ L2) = dP K j L1 ++ dP K j L2 := by
  induction L1 with
  | nil => rfl
  | cons x L1 ih => show _ :: dP K j (L1 ++ L2) = _ :: (dP K j L1 ++ dP K j L2); rw [ih]

def tder (j : Nat) (t : Term R) : Term R := (K.mul t.1 (cN K (nthE j t.2)), decAt j t.2)

theorem leib_TL (j : Nat) (t : Term R) : ∀ B : List (Term R),
    Gp K (dP K j (B.map (mulT K t))) = K.add (Gp K (B.map (mulT K (tder K j t)))) (Gp K ((dP K j B).map (mulT K t)))
  | [] => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | s :: B => by
    have ih := leib_TL j t B
    show Gp K (dP K j [mulT K t s] ++ dP K j (B.map (mulT K t))) = K.add (Gp K (mulT K (tder K j t) s :: B.map _))
      (Gp K (mulT K t (tder K j s) :: (dP K j B).map (mulT K t)))
    rw [Gp_app, ih, leib_TT, Gp_cons' K (mulT K (tder K j t) s), Gp_cons' K (mulT K t (tder K j s))]
    show K.add (K.add (Gp K [mulT K (tder K j t) s]) (Gp K [mulT K t (tder K j s)])) _ = _
    lib_ring

/-- **Leibniz rule (at the level of Gp).** -/
theorem leib (j : Nat) (B : List (Term R)) : ∀ A : List (Term R),
    Gp K (dP K j (mulP K A B)) = K.add (Gp K (mulP K (dP K j A) B)) (Gp K (mulP K A (dP K j B)))
  | [] => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | t :: A => by
    show Gp K (dP K j (B.map (mulT K t) ++ mulP K A B)) = K.add (Gp K (B.map (mulT K (tder K j t)) ++ mulP K (dP K j A) B))
      (Gp K ((dP K j B).map (mulT K t) ++ mulP K A (dP K j B)))
    rw [dP_app, Gp_app, Gp_app, Gp_app, leib_TL, leib j B A]
    lib_ring

/-! ### the bilinear form Gp(A·B) and its symmetry -/

theorem addE_comm : ∀ α β : List Nat, addE α β = addE β α
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: α, b :: β => by show (a + b) :: addE α β = (b + a) :: addE β α; rw [Nat.add_comm, addE_comm α β]

/-- Σ_{s ∈ B} c_t c_s G(x^{α_t + α_s}) -/
def row (t : Term R) : List (Term R) → R
  | [] => K.zero
  | s :: B => K.add (K.mul (K.mul t.1 s.1) (cN K (GM (addE t.2 s.2)))) (row t B)

def Bf : List (Term R) → List (Term R) → R
  | [], _ => K.zero
  | t :: A, B => K.add (row K t B) (Bf A B)

theorem Gp_row (t : Term R) : ∀ B : List (Term R), Gp K (B.map (mulT K t)) = row K t B
  | [] => rfl
  | s :: B => by show K.add _ (Gp K (B.map (mulT K t))) = K.add _ (row K t B); rw [Gp_row t B]; rfl

theorem Gp_mulP (B : List (Term R)) : ∀ A : List (Term R), Gp K (mulP K A B) = Bf K A B
  | [] => rfl
  | t :: A => by
    show Gp K (B.map (mulT K t) ++ mulP K A B) = K.add (row K t B) (Bf K A B)
    rw [Gp_app, Gp_row, Gp_mulP B A]

/-- column sums: Σ_{t ∈ A} c_t c_s G(x^{α_t+α_s}) -/
def col (s : Term R) : List (Term R) → R
  | [] => K.zero
  | t :: A => K.add (K.mul (K.mul t.1 s.1) (cN K (GM (addE t.2 s.2)))) (col s A)

theorem Bf_cons_r (s : Term R) (B : List (Term R)) : ∀ A : List (Term R), Bf K A (s :: B) = K.add (col K s A) (Bf K A B)
  | [] => (K.zero_add _).symm
  | t :: A => by
    show K.add (K.add _ (row K t B)) (Bf K A (s :: B)) = K.add (K.add _ (col K s A)) (K.add (row K t B) (Bf K A B))
    rw [Bf_cons_r s B A]; lib_ring

theorem row_col (s : Term R) : ∀ A : List (Term R), col K s A = row K s A
  | [] => rfl
  | t :: A => by
    show K.add (K.mul (K.mul t.1 s.1) (cN K (GM (addE t.2 s.2)))) (col K s A)
      = K.add (K.mul (K.mul s.1 t.1) (cN K (GM (addE s.2 t.2)))) (row K s A)
    rw [row_col s A, addE_comm, K.mul_comm t.1]

/-- **Symmetry:** Gp(A·B) = Gp(B·A). -/
theorem Bf_comm : ∀ A B : List (Term R), Bf K A B = Bf K B A
  | A, [] => by
    induction A with
    | nil => rfl
    | cons t A ih => show K.add (row K t []) (Bf K A []) = K.zero; rw [ih]; show K.add K.zero K.zero = K.zero; rw [K.zero_add]
  | A, s :: B => by
    rw [Bf_cons_r, Bf_comm A B, row_col]; rfl

theorem addE_assoc : ∀ α β γ : List Nat, addE (addE α β) γ = addE α (addE β γ)
  | [], _, _ => rfl
  | a :: α, [], [] => rfl
  | a :: α, [], c :: γ => rfl
  | a :: α, b :: β, [] => rfl
  | a :: α, b :: β, c :: γ => by
    show (a + b + c) :: addE (addE α β) γ = (a + (b + c)) :: addE α (addE β γ)
    rw [Nat.add_assoc, addE_assoc α β γ]

theorem row_app (t : Term R) (L1 L2 : List (Term R)) : row K t (L1 ++ L2) = K.add (row K t L1) (row K t L2) := by
  induction L1 with
  | nil => exact (K.zero_add _).symm
  | cons s L1 ih => show K.add _ (row K t (L1 ++ L2)) = K.add (K.add _ (row K t L1)) _; rw [ih]; lib_ring

theorem Bf_app_l (A1 A2 B : List (Term R)) : Bf K (A1 ++ A2) B = K.add (Bf K A1 B) (Bf K A2 B) := by
  induction A1 with
  | nil => exact (K.zero_add _).symm
  | cons t A1 ih => show K.add _ (Bf K (A1 ++ A2) B) = K.add (K.add _ (Bf K A1 B)) _; rw [ih]; lib_ring

theorem row_map (t s : Term R) : ∀ C : List (Term R), row K t (C.map (mulT K s)) = row K (mulT K t s) C
  | [] => rfl
  | u :: C => by
    show K.add (K.mul (K.mul t.1 (K.mul s.1 u.1)) (cN K (GM (addE t.2 (addE s.2 u.2))))) (row K t (C.map (mulT K s)))
      = K.add (K.mul (K.mul (K.mul t.1 s.1) u.1) (cN K (GM (addE (addE t.2 s.2) u.2)))) (row K (mulT K t s) C)
    rw [row_map t s C, addE_assoc]
    congr 1; lib_ring

theorem row_mulP (t : Term R) (C : List (Term R)) : ∀ B : List (Term R),
    row K t (mulP K B C) = Bf K (B.map (mulT K t)) C
  | [] => rfl
  | s :: B => by
    show row K t (C.map (mulT K s) ++ mulP K B C) = K.add (row K (mulT K t s) C) (Bf K (B.map (mulT K t)) C)
    rw [row_app, row_map, row_mulP t C B]

/-- **Associativity:** Gp((A·B)·C) = Gp(A·(B·C)). -/
theorem Bf_assoc (B C : List (Term R)) : ∀ A : List (Term R), Bf K (mulP K A B) C = Bf K A (mulP K B C)
  | [] => rfl
  | t :: A => by
    show Bf K (B.map (mulT K t) ++ mulP K A B) C = K.add (row K t (mulP K B C)) (Bf K A (mulP K B C))
    rw [Bf_app_l, row_mulP, Bf_assoc B C A]

/-! ### test-equivalence and its congruence properties -/

/-- all exponent lists have length n -/
def LenP (n : Nat) : List (Term R) → Prop
  | [] => True
  | t :: p => t.2.length = n ∧ LenP n p

theorem lenP_app (n : Nat) : ∀ p q : List (Term R), LenP n p → LenP n q → LenP n (p ++ q)
  | [], _, _, hq => hq
  | _ :: p, q, hp, hq => ⟨hp.1, lenP_app n p q hp.2 hq⟩

theorem len_addE : ∀ α β : List Nat, α.length = β.length → (addE α β).length = α.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: α, _ :: β, h => congrArg Nat.succ (len_addE α β (Nat.succ.inj h))

theorem lenP_map (n : Nat) (t : Term R) (ht : t.2.length = n) : ∀ B : List (Term R), LenP n B → LenP n (B.map (mulT K t))
  | [], _ => trivial
  | s :: B, h => ⟨by show (addE t.2 s.2).length = n; rw [len_addE _ _ (ht.trans h.1.symm), ht], lenP_map n t ht B h.2⟩

theorem lenP_mulP (n : Nat) (B : List (Term R)) (hB : LenP n B) : ∀ A : List (Term R), LenP n A → LenP n (mulP K A B)
  | [], _ => trivial
  | t :: A, h => lenP_app n _ _ (lenP_map K n t h.1 B hB) (lenP_mulP n B hB A h.2)

theorem len_incAt : ∀ (i : Nat) (α : List Nat), (incAt i α).length = α.length
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: α => congrArg Nat.succ (len_incAt i α)

theorem lenP_xi (n i : Nat) : ∀ p : List (Term R), LenP n p → LenP n (xi i p)
  | [], _ => trivial
  | t :: p, h => ⟨(len_incAt i t.2).trans h.1, lenP_xi n i p h.2⟩

theorem lenP_dP (n i : Nat) : ∀ p : List (Term R), LenP n p → LenP n (dP K i p)
  | [], _ => trivial
  | t :: p, h => ⟨(len_decAt i t.2).trans h.1, lenP_dP n i p h.2⟩

theorem wide_of_len (n i : Nat) (hi : i < n) : ∀ p : List (Term R), LenP n p → Wide i p
  | [], _ => trivial
  | t :: p, h => ⟨by rw [h.1]; exact hi, wide_of_len n i hi p h.2⟩

theorem inc_addE : ∀ (j : Nat) (α β : List Nat), j < β.length → α.length = β.length →
    incAt j (addE α β) = addE α (incAt j β)
  | _, _, [], h, _ => absurd h (Nat.not_lt_zero _)
  | _, [], _ :: _, _, h => Nat.noConfusion h
  | 0, a :: α, b :: β, _, _ => by show (a + b + 1) :: _ = (a + (b + 1)) :: _; rw [Nat.add_assoc]
  | j + 1, a :: α, b :: β, h, hl => by
    show (a + b) :: incAt j (addE α β) = (a + b) :: addE α (incAt j β)
    rw [inc_addE j α β (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj hl)]

theorem xi_map (n j : Nat) (hj : j < n) (t : Term R) (ht : t.2.length = n) : ∀ B : List (Term R), LenP n B →
    xi j (B.map (mulT K t)) = (xi j B).map (mulT K t)
  | [], _ => rfl
  | s :: B, h => by
    show (K.mul t.1 s.1, incAt j (addE t.2 s.2)) :: xi j (B.map (mulT K t)) = (K.mul t.1 s.1, addE t.2 (incAt j s.2)) :: _
    rw [inc_addE j t.2 s.2 (by rw [h.1]; exact hj) (ht.trans h.1.symm), xi_map n j hj t ht B h.2]
    rfl

theorem xi_app (j : Nat) (L1 L2 : List (Term R)) : xi j (L1 ++ L2) = xi j L1 ++ xi j L2 := by
  induction L1 with
  | nil => rfl
  | cons x L1 ih => show _ :: xi j (L1 ++ L2) = _ :: (xi j L1 ++ xi j L2); rw [ih]

theorem xi_mulP (n j : Nat) (hj : j < n) (B : List (Term R)) (hB : LenP n B) : ∀ A : List (Term R), LenP n A →
    xi j (mulP K A B) = mulP K A (xi j B)
  | [], _ => rfl
  | t :: A, h => by
    show xi j (B.map (mulT K t) ++ mulP K A B) = (xi j B).map (mulT K t) ++ mulP K A (xi j B)
    rw [xi_app, xi_map K n j hj t h.1 B hB, xi_mulP n j hj B hB A h.2]

/-- **The derivative under the pairing:** Gp(∂_j p · r) = Gp(p · x_j r) − Gp(p · ∂_j r). -/
theorem dP_pair (n j : Nat) (hj : j < n) (p r : List (Term R)) (hp : LenP n p) (hr : LenP n r) :
    Bf K (dP K j p) r = K.add (Bf K p (xi j r)) (K.neg (Bf K p (dP K j r))) := by
  have l := leib K j r p
  have ibp := Gp_ibp K j (mulP K p r) (wide_of_len n j hj _ (lenP_mulP K n r hr p hp))
  rw [xi_mulP K n j hj r hr p hp, Gp_mulP] at ibp
  rw [← ibp, Gp_mulP, Gp_mulP] at l
  rw [← Gp_mulP, ← Gp_mulP K (dP K j r) p] at *
  rw [Gp_mulP, Gp_mulP] at l ⊢
  rw [l]; lib_ring

/-- test-equivalence among polynomials in n variables -/
def Eqv (n : Nat) (p q : List (Term R)) : Prop := ∀ r : List (Term R), LenP n r → Bf K p r = Bf K q r

theorem eqv_mul_r (n : Nat) (p q s : List (Term R)) (hs : LenP n s) (h : Eqv K n p q) :
    Eqv K n (mulP K p s) (mulP K q s) := fun r hr => by
  rw [Bf_assoc, Bf_assoc]; exact h _ (lenP_mulP K n r hr s hs)

theorem eqv_mul_l (n : Nat) (p q s : List (Term R)) (hs : LenP n s) (h : Eqv K n p q) :
    Eqv K n (mulP K s p) (mulP K s q) := fun r hr => by
  calc Bf K (mulP K s p) r = Bf K s (mulP K p r) := Bf_assoc K p r s
    _ = Bf K (mulP K p r) s := Bf_comm K _ _
    _ = Bf K p (mulP K r s) := Bf_assoc K r s p
    _ = Bf K q (mulP K r s) := h _ (lenP_mulP K n s hs r hr)
    _ = Bf K (mulP K q r) s := (Bf_assoc K r s q).symm
    _ = Bf K s (mulP K q r) := Bf_comm K _ _
    _ = Bf K (mulP K s q) r := (Bf_assoc K q r s).symm

theorem eqv_dP (n j : Nat) (hj : j < n) (p q : List (Term R)) (hp : LenP n p) (hq : LenP n q) (h : Eqv K n p q) :
    Eqv K n (dP K j p) (dP K j q) := fun r hr => by
  rw [dP_pair K n j hj p r hp hr, dP_pair K n j hj q r hq hr, h _ (lenP_xi n j r hr), h _ (lenP_dP K n j r hr)]

/-! ### Leibniz up to test-equivalence -/

theorem row_single_eq (c d e : R) (δ : List Nat) (h : e = K.add c d) : ∀ r : List (Term R),
    row K (e, δ) r = K.add (row K (c, δ) r) (row K (d, δ) r)
  | [] => (K.zero_add _).symm
  | u :: r => by
    show K.add (K.mul (K.mul e u.1) (cN K (GM (addE δ u.2)))) (row K (e, δ) r) = K.add (K.add (K.mul (K.mul c u.1) (cN K (GM (addE δ u.2)))) (row K (c, δ) r)) (K.add (K.mul (K.mul d u.1) (cN K (GM (addE δ u.2)))) (row K (d, δ) r))
    rw [row_single_eq c d e δ h r, h]; lib_ring

theorem row_zero_coef (δ : List Nat) : ∀ r : List (Term R), row K (K.zero, δ) r = K.zero
  | [] => rfl
  | u :: r => by
    show K.add (K.mul (K.mul K.zero u.1) _) (row K (K.zero, δ) r) = K.zero
    rw [row_zero_coef δ r, K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm K.zero, DetChain.mul_zero, K.zero_add]

theorem row_coef (x y : R) (δ : List Nat) (h : x = y) (r : List (Term R)) : row K (x, δ) r = row K (y, δ) r := by rw [h]

/-- Leibniz for two terms, tested against any r -/
theorem leibT_row (j : Nat) (t s : Term R) (r : List (Term R)) :
    row K (K.mul (K.mul t.1 s.1) (cN K (nthE j (addE t.2 s.2))), decAt j (addE t.2 s.2)) r
      = K.add (row K (mulT K (tder K j t) s) r) (row K (mulT K t (tder K j s)) r) := by
  obtain ⟨c, α⟩ := t
  obtain ⟨d, β⟩ := s
  show row K (K.mul (K.mul c d) (cN K (nthE j (addE α β))), decAt j (addE α β)) r
    = K.add (row K (K.mul (K.mul c (cN K (nthE j α))) d, addE (decAt j α) β) r) (row K (K.mul c (K.mul d (cN K (nthE j β))), addE α (decAt j β)) r)
  rw [nth_addE, cN_add]
  have z0 : cN K 0 = K.zero := rfl
  generalize ea : nthE j α = A at *
  generalize eb : nthE j β = B at *
  cases Nat.lt_or_ge A 1 with
  | inl ha =>
    have za : A = 0 := Nat.le_antisymm (Nat.le_of_lt_succ ha) (Nat.zero_le _)
    subst za
    rw [z0, row_coef K (K.mul (K.mul c K.zero) d) K.zero _ (by lib_ring), row_zero_coef, K.zero_add]
    cases Nat.lt_or_ge B 1 with
    | inl hb =>
      have zb : B = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.zero_le _)
      subst zb
      rw [z0, row_coef K (K.mul (K.mul c d) K.zero) K.zero _ (by lib_ring),
        row_coef K (K.mul c (K.mul d K.zero)) K.zero _ (by lib_ring), row_zero_coef, row_zero_coef, K.zero_add]
    | inr hb =>
      rw [← dec_addE_r j α β (by rw [eb]; exact hb)]
      rw [K.zero_add]
      exact row_coef K (K.mul (K.mul c d) (cN K B)) (K.mul c (K.mul d (cN K B))) _ (by lib_ring) r
  | inr ha =>
    cases Nat.lt_or_ge B 1 with
    | inl hb =>
      have zb : B = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.zero_le _)
      subst zb
      rw [z0, row_coef K (K.mul c (K.mul d K.zero)) K.zero _ (by lib_ring), row_zero_coef, DetChain.add_zero',
        ← dec_addE_l j α β (by rw [ea]; exact ha)]
      rw [DetChain.add_zero']
      exact row_coef K (K.mul (K.mul c d) (cN K A)) (K.mul (K.mul c (cN K A)) d) _ (by lib_ring) r
    | inr hb =>
      rw [← dec_addE_l j α β (by rw [ea]; exact ha), ← dec_addE_r j α β (by rw [eb]; exact hb)]
      exact row_single_eq K (K.mul (K.mul c (cN K A)) d) (K.mul c (K.mul d (cN K B))) _ _ (by lib_ring) r

theorem Bf_single (t : Term R) (r : List (Term R)) : Bf K [t] r = row K t r := by
  show K.add (row K t r) K.zero = row K t r; rw [DetChain.add_zero']

theorem leibT_L (j : Nat) (t : Term R) (r : List (Term R)) : ∀ B : List (Term R),
    Bf K (dP K j (B.map (mulT K t))) r = K.add (Bf K (B.map (mulT K (tder K j t))) r) (Bf K ((dP K j B).map (mulT K t)) r)
  | [] => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | s :: B => by
    show K.add (row K _ r) (Bf K (dP K j (B.map (mulT K t))) r)
      = K.add (K.add (row K (mulT K (tder K j t) s) r) (Bf K (B.map (mulT K (tder K j t))) r))
          (K.add (row K (mulT K t (tder K j s)) r) (Bf K ((dP K j B).map (mulT K t)) r))
    rw [leibT_L j t r B]
    show K.add (row K (K.mul (K.mul t.1 s.1) (cN K (nthE j (addE t.2 s.2))), decAt j (addE t.2 s.2)) r) _ = _
    rw [leibT_row]
    generalize row K (mulT K (tder K j t) s) r = x1
    generalize row K (mulT K t (tder K j s)) r = x2
    generalize Bf K (List.map (mulT K (tder K j t)) B) r = x3
    generalize Bf K (List.map (mulT K t) (dP K j B)) r = x4
    lib_ring

/-- **Leibniz up to test-equivalence.** -/
theorem leib_eqv (n j : Nat) (A B : List (Term R)) :
    Eqv K n (dP K j (mulP K A B)) (mulP K (dP K j A) B ++ mulP K A (dP K j B)) := fun r _ => by
  rw [Bf_app_l]
  induction A with
  | nil => show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | cons t A ih =>
    show Bf K (dP K j (B.map (mulT K t) ++ mulP K A B)) r
      = K.add (Bf K (B.map (mulT K (tder K j t)) ++ mulP K (dP K j A) B) r) (Bf K ((dP K j B).map (mulT K t) ++ mulP K A (dP K j B)) r)
    rw [dP_app, Bf_app_l, Bf_app_l, Bf_app_l, leibT_L, ih]; lib_ring

/-! ### the algebra of test-equivalence -/

theorem eqv_refl (n : Nat) (p : List (Term R)) : Eqv K n p p := fun _ _ => rfl
theorem eqv_symm (n : Nat) (p q : List (Term R)) (h : Eqv K n p q) : Eqv K n q p := fun r hr => (h r hr).symm
theorem eqv_trans (n : Nat) (p q s : List (Term R)) (h1 : Eqv K n p q) (h2 : Eqv K n q s) : Eqv K n p s :=
  fun r hr => (h1 r hr).trans (h2 r hr)

theorem eqv_app (n : Nat) (p q p' q' : List (Term R)) (h : Eqv K n p q) (h' : Eqv K n p' q') :
    Eqv K n (p ++ p') (q ++ q') := fun r hr => by rw [Bf_app_l, Bf_app_l, h r hr, h' r hr]

def scaleT (c : R) (p : List (Term R)) : List (Term R) := p.map (fun s => (K.mul c s.1, s.2))

theorem row_scale (c : R) (t : Term R) : ∀ r : List (Term R), row K (K.mul c t.1, t.2) r = K.mul c (row K t r)
  | [] => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | u :: r => by
    show K.add (K.mul (K.mul (K.mul c t.1) u.1) (cN K (GM (addE t.2 u.2)))) (row K (K.mul c t.1, t.2) r)
      = K.mul c (K.add (K.mul (K.mul t.1 u.1) (cN K (GM (addE t.2 u.2)))) (row K t r))
    rw [row_scale c t r]; lib_ring

theorem Bf_scale (c : R) (r : List (Term R)) : ∀ p : List (Term R), Bf K (scaleT K c p) r = K.mul c (Bf K p r)
  | [] => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | t :: p => by
    show K.add (row K (K.mul c t.1, t.2) r) (Bf K (scaleT K c p) r) = K.mul c (K.add (row K t r) (Bf K p r))
    rw [row_scale, Bf_scale c r p, K.distrib]

theorem eqv_scale (n : Nat) (c : R) (p q : List (Term R)) (h : Eqv K n p q) : Eqv K n (scaleT K c p) (scaleT K c q) :=
  fun r hr => by rw [Bf_scale, Bf_scale, h r hr]

/-- row of a product term is symmetric -/
theorem row_mulT_comm (t s : Term R) : ∀ r : List (Term R), row K (mulT K t s) r = row K (mulT K s t) r
  | [] => rfl
  | u :: r => by
    show K.add (K.mul (K.mul (K.mul t.1 s.1) u.1) (cN K (GM (addE (addE t.2 s.2) u.2)))) (row K (mulT K t s) r)
      = K.add (K.mul (K.mul (K.mul s.1 t.1) u.1) (cN K (GM (addE (addE s.2 t.2) u.2)))) (row K (mulT K s t) r)
    rw [row_mulT_comm t s r, addE_comm t.2 s.2, K.mul_comm t.1 s.1]

theorem Bf_map_mulT (t : Term R) (r : List (Term R)) : ∀ B : List (Term R),
    Bf K (B.map (mulT K t)) r = Bf K (B.map (fun s => mulT K s t)) r
  | [] => rfl
  | s :: B => by
    show K.add (row K (mulT K t s) r) _ = K.add (row K (mulT K s t) r) _
    rw [row_mulT_comm, Bf_map_mulT t r B]

/-- Σ_{a ∈ A} Σ_{b ∈ B} f(a, b) = Σ_{b ∈ B} Σ_{a ∈ A} f(a, b) for f = row of the product term -/
theorem Bf_mulP_swap (r : List (Term R)) : ∀ A B : List (Term R),
    Bf K (mulP K A B) r = Bf K (mulP K B A) r
  | [], B => by
    show K.zero = Bf K (mulP K B []) r
    induction B with
    | nil => rfl
    | cons s B ih => show K.zero = Bf K (mulP K B []) r; exact ih
  | t :: A, B => by
    show Bf K (B.map (mulT K t) ++ mulP K A B) r = Bf K (mulP K B (t :: A)) r
    rw [Bf_app_l, Bf_mulP_swap r A B]
    -- Bf (B.map (mulT t)) r + Bf (mulP B A) r = Bf (mulP B (t :: A)) r
    clear Bf_mulP_swap
    induction B with
    | nil => show K.add K.zero K.zero = K.zero; rw [K.zero_add]
    | cons s B ih =>
      show K.add (K.add (row K (mulT K t s) r) (Bf K (B.map (mulT K t)) r)) (Bf K ((A.map (mulT K s)) ++ mulP K B A) r)
        = Bf K ((t :: A).map (mulT K s) ++ mulP K B (t :: A)) r
      rw [Bf_app_l, Bf_app_l, ← ih]
      show _ = K.add (K.add (row K (mulT K s t) r) (Bf K (A.map (mulT K s)) r)) _
      rw [row_mulT_comm]; lib_ring

theorem eqv_mul_comm (n : Nat) (A B : List (Term R)) : Eqv K n (mulP K A B) (mulP K B A) := fun r _ => Bf_mulP_swap K r A B

theorem mulT_assoc (x y z : Term R) : mulT K (mulT K x y) z = mulT K x (mulT K y z) := by
  show (K.mul (K.mul x.1 y.1) z.1, addE (addE x.2 y.2) z.2) = (K.mul x.1 (K.mul y.1 z.1), addE x.2 (addE y.2 z.2))
  rw [K.mul_assoc, addE_assoc]

theorem map_app' {α β : Type} (f : α → β) : ∀ L1 L2 : List α, (L1 ++ L2).map f = L1.map f ++ L2.map f
  | [], _ => rfl
  | x :: L1, L2 => by show f x :: (L1 ++ L2).map f = f x :: (L1.map f ++ L2.map f); rw [map_app' f L1 L2]

theorem app_assoc' {α : Type} : ∀ L1 L2 L3 : List α, (L1 ++ L2) ++ L3 = L1 ++ (L2 ++ L3)
  | [], _, _ => rfl
  | x :: L1, L2, L3 => by show x :: ((L1 ++ L2) ++ L3) = x :: (L1 ++ (L2 ++ L3)); rw [app_assoc' L1 L2 L3]

theorem mulP_app_l (L1 L2 Z : List (Term R)) : mulP K (L1 ++ L2) Z = mulP K L1 Z ++ mulP K L2 Z := by
  induction L1 with
  | nil => rfl
  | cons x L1 ih => show Z.map (mulT K x) ++ mulP K (L1 ++ L2) Z = (Z.map (mulT K x) ++ mulP K L1 Z) ++ mulP K L2 Z; rw [ih, app_assoc']

theorem map_mulT_map (x y : Term R) : ∀ Z : List (Term R), (Z.map (mulT K y)).map (mulT K x) = Z.map (mulT K (mulT K x y))
  | [] => rfl
  | z :: Z => by
    show mulT K x (mulT K y z) :: _ = mulT K (mulT K x y) z :: _
    rw [mulT_assoc, map_mulT_map x y Z]

theorem mulP_map (x : Term R) (Z : List (Term R)) : ∀ Y : List (Term R), mulP K (Y.map (mulT K x)) Z = (mulP K Y Z).map (mulT K x)
  | [] => rfl
  | y :: Y => by
    show Z.map (mulT K (mulT K x y)) ++ mulP K (Y.map (mulT K x)) Z = (Z.map (mulT K y) ++ mulP K Y Z).map (mulT K x)
    rw [map_app', map_mulT_map, mulP_map x Z Y]

/-- **The product of term lists is associative, as lists.** -/
theorem mulP_assoc (Y Z : List (Term R)) : ∀ X : List (Term R), mulP K (mulP K X Y) Z = mulP K X (mulP K Y Z)
  | [] => rfl
  | x :: X => by
    show mulP K (Y.map (mulT K x) ++ mulP K X Y) Z = (mulP K Y Z).map (mulT K x) ++ mulP K X (mulP K Y Z)
    rw [mulP_app_l, mulP_map, mulP_assoc Y Z X]

theorem eqv_mul_assoc (n : Nat) (A B C : List (Term R)) : Eqv K n (mulP K (mulP K A B) C) (mulP K A (mulP K B C)) := by
  rw [mulP_assoc]; exact eqv_refl K n _

end GaussPoly

#print axioms GaussPoly.Gp_ibp
#print axioms GaussPoly.unique_mono
#print axioms GaussPoly.leib_TT
#print axioms GaussPoly.leib
#print axioms GaussPoly.Bf_comm
#print axioms GaussPoly.Bf_assoc
#print axioms GaussPoly.dP_pair
#print axioms GaussPoly.eqv_dP
#print axioms GaussPoly.eqv_mul_l
#print axioms GaussPoly.leib_eqv
#print axioms GaussPoly.eqv_mul_comm
#print axioms GaussPoly.eqv_mul_assoc
