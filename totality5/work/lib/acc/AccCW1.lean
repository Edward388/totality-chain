import lib.acc.AccMod2Affine
/-
  lib/acc/AccCW1.lean — T46 shared library, P vs NP cell 5' (round 312, wall W50 attack (b'')). First part of a
  Chevalley–Warning tool over F_3 (numbers read mod 3). sumAll N g = Σ_{x ∈ {0,1,2}^N} g x (variables x_0..x_{N-1},
  others 0). If g does not depend on some x_j with j < N, then 3 ∣ sumAll N g (vanish). Square monomials
  c · Π_{j ∈ J} x_j^2 with |J| < N miss some variable (miss) and so sum to 0 mod 3 (term_vanish); the same holds for
  any list of such terms (terms_vanish).
    upd, sumAll, agree, Indep, upd_agree, upd_top, upd_ext, sumAll_congr, vanish, sumAll_add, sumAll_zero, del, memB,
    mem_del, len_del, miss, prodL, prodL_agree, evT, term_vanish, evL, lenOK, terms_vanish
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCW1
open LibMod

def upd (x : Nat → Nat) (N t : Nat) (j : Nat) : Nat := cond (Nat.beq j N) t (x j)

def sumAll : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, g => g (fun _ => 0)
  | N + 1, g => sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2))

/-- x and y agree off j. -/
def agree (j : Nat) (x y : Nat → Nat) : Prop := ∀ i, i ≠ j → x i = y i

/-- g respects pointwise equality and ignores x_j. -/
def Indep (j : Nat) (g : (Nat → Nat) → Nat) : Prop :=
  ∀ x y, agree j x y → g x = g y

theorem upd_agree (j N t : Nat) (x y : Nat → Nat) (h : agree j x y) : agree j (upd x N t) (upd y N t) := by
  intro i hi
  show cond (Nat.beq i N) t (x i) = cond (Nat.beq i N) t (y i)
  rw [h i hi]

theorem upd_top (N t t' : Nat) (x : Nat → Nat) : agree N (upd x N t) (upd x N t') := by
  intro i hi
  show cond (Nat.beq i N) t (x i) = cond (Nat.beq i N) t' (x i)
  rw [LibAccMod2Affine.beq_ne hi]; rfl

theorem upd_ext (N t : Nat) (x y : Nat → Nat) (h : ∀ i, x i = y i) : ∀ i, upd x N t i = upd y N t i := by
  intro i
  show cond (Nat.beq i N) t (x i) = cond (Nat.beq i N) t (y i)
  rw [h i]

theorem sumAll_congr : ∀ N (g h : (Nat → Nat) → Nat), (∀ x, g x = h x) → sumAll N g = sumAll N h
  | 0, g, h, e => e _
  | N + 1, g, h, e => by
    show sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2))
      = sumAll N (fun x => h (upd x N 0)) + sumAll N (fun x => h (upd x N 1)) + sumAll N (fun x => h (upd x N 2))
    rw [sumAll_congr N _ (fun x => h (upd x N 0)) (fun x => e _), sumAll_congr N _ (fun x => h (upd x N 1)) (fun x => e _),
      sumAll_congr N _ (fun x => h (upd x N 2)) (fun x => e _)]

/-- **If g ignores x_j (j < N), then Σ_{x ∈ {0,1,2}^N} g x ≡ 0 (mod 3).** -/
theorem vanish : ∀ N (j : Nat) (g : (Nat → Nat) → Nat), j < N → Indep j g → md 3 (sumAll N g) = 0
  | 0, j, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | N + 1, j, g, hj, hg => by
    show md 3 (sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2))) = 0
    match Nat.lt_or_ge j N with
    | .inl hl =>
      have i0 := vanish N j (fun x => g (upd x N 0)) hl (fun x y h => hg _ _ (upd_agree j N 0 x y h))
      have i1 := vanish N j (fun x => g (upd x N 1)) hl (fun x y h => hg _ _ (upd_agree j N 1 x y h))
      have i2 := vanish N j (fun x => g (upd x N 2)) hl (fun x y h => hg _ _ (upd_agree j N 2 x y h))
      rw [md_add (by decide : 0 < 3), md_add (by decide : 0 < 3) (sumAll N _), i0, i1, i2]; rfl
    | .inr hg' =>
      have e : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg'
      subst e
      rw [sumAll_congr j (fun x => g (upd x j 1)) (fun x => g (upd x j 0)) (fun x => hg _ _ (upd_top j 1 0 x)),
        sumAll_congr j (fun x => g (upd x j 2)) (fun x => g (upd x j 0)) (fun x => hg _ _ (upd_top j 2 0 x))]
      generalize sumAll j (fun x => g (upd x j 0)) = A
      rw [show A + A + A = 0 + 3 * A by lib_nat, md_add_mul (by decide : 0 < 3)]; rfl

theorem sumAll_add : ∀ N (g h : (Nat → Nat) → Nat), sumAll N (fun x => g x + h x) = sumAll N g + sumAll N h
  | 0, _, _ => rfl
  | N + 1, g, h => by
    show sumAll N (fun x => g (upd x N 0) + h (upd x N 0)) + sumAll N (fun x => g (upd x N 1) + h (upd x N 1))
        + sumAll N (fun x => g (upd x N 2) + h (upd x N 2))
      = (sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2)))
        + (sumAll N (fun x => h (upd x N 0)) + sumAll N (fun x => h (upd x N 1)) + sumAll N (fun x => h (upd x N 2)))
    rw [sumAll_add N (fun x => g (upd x N 0)) (fun x => h (upd x N 0)), sumAll_add N (fun x => g (upd x N 1)) (fun x => h (upd x N 1)),
      sumAll_add N (fun x => g (upd x N 2)) (fun x => h (upd x N 2))]
    lib_nat

theorem sumAll_zero : ∀ N, sumAll N (fun _ => 0) = 0
  | 0 => rfl
  | N + 1 => by
    show sumAll N (fun _ => 0) + sumAll N (fun _ => 0) + sumAll N (fun _ => 0) = 0
    rw [sumAll_zero N]

/-- delete every copy of a from a list. -/
def del (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => cond (Nat.beq b a) (del a l) (b :: del a l)

def memB (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => Nat.beq b a || memB a l

theorem mem_del (a i : Nat) (hi : i ≠ a) : ∀ l, memB i (del a l) = memB i l
  | [] => rfl
  | b :: l => by
    show memB i (cond (Nat.beq b a) (del a l) (b :: del a l)) = (Nat.beq b i || memB i l)
    cases h : Nat.beq b a
    · show (Nat.beq b i || memB i (del a l)) = _
      rw [mem_del a i hi l]
    · have e : b = a := Nat.eq_of_beq_eq_true h
      rw [e, LibAccMod2Affine.beq_ne (fun q => hi q.symm)]
      show memB i (del a l) = (false || memB i l)
      rw [mem_del a i hi l]; rfl

theorem len_del (a : Nat) : ∀ l, memB a l = true → (del a l).length + 1 ≤ l.length
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    show (cond (Nat.beq b a) (del a l) (b :: del a l)).length + 1 ≤ l.length + 1
    cases hb : Nat.beq b a
    · have h' : memB a l = true := by
        have q : (Nat.beq b a || memB a l) = true := h
        rw [hb] at q; exact q
      exact Nat.succ_le_succ (len_del a l h')
    · exact Nat.succ_le_succ (del_le a l)
where
  del_le (a : Nat) : ∀ l, (del a l).length ≤ l.length
    | [] => Nat.le_refl 0
    | b :: l => by
      show (cond (Nat.beq b a) (del a l) (b :: del a l)).length ≤ l.length + 1
      cases Nat.beq b a
      · exact Nat.succ_le_succ (del_le a l)
      · exact Nat.le_succ_of_le (del_le a l)

/-- **A list of length < N misses some j < N.** -/
theorem miss : ∀ N (l : List Nat), l.length < N → ∃ j, j < N ∧ memB j l = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, l, h => by
    cases hm : memB N l
    · exact ⟨N, Nat.lt_succ_self N, hm⟩
    · have hl : (del N l).length < N := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (len_del N l hm)) (Nat.le_of_lt_succ h)
      match miss N (del N l) hl with
      | ⟨j, hj, hn⟩ =>
        refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
        rw [← mem_del N j (Nat.ne_of_lt hj) l]; exact hn

def prodL (x : Nat → Nat) : List Nat → Nat
  | [] => 1
  | j :: J => x j * x j * prodL x J

theorem prodL_agree (j : Nat) (x y : Nat → Nat) (h : agree j x y) : ∀ J, memB j J = false → prodL x J = prodL y J
  | [], _ => rfl
  | i :: J, hm => by
    have q : (Nat.beq i j || memB j J) = false := hm
    cases hi : Nat.beq i j
    · rw [hi] at q
      have ne : i ≠ j := fun e => by rw [e, LibMod.beq_self] at hi; exact Bool.noConfusion hi
      show x i * x i * prodL x J = y i * y i * prodL y J
      rw [h i ne, prodL_agree j x y h J q]
    · rw [hi] at q; exact Bool.noConfusion q

/-- value of the term c · Π_{j ∈ J} x_j^2. -/
def evT (t : Prod Nat (List Nat)) (x : Nat → Nat) : Nat := t.1 * prodL x t.2

theorem term_vanish (N : Nat) (t : Prod Nat (List Nat)) (h : t.2.length < N) : md 3 (sumAll N (evT t)) = 0 :=
  match miss N t.2 h with
  | ⟨j, hj, hm⟩ => vanish N j (evT t) hj (fun x y hxy => by
      show t.1 * prodL x t.2 = t.1 * prodL y t.2
      rw [prodL_agree j x y hxy t.2 hm])

def evL (ts : List (Prod Nat (List Nat))) (x : Nat → Nat) : Nat :=
  match ts with
  | [] => 0
  | t :: ts => evT t x + evL ts x

def lenOK (N : Nat) : List (Prod Nat (List Nat)) → Prop
  | [] => True
  | t :: ts => t.2.length < N ∧ lenOK N ts

/-- **A sum of square monomials, each in fewer than N variables, sums to 0 mod 3 over {0,1,2}^N.** -/
theorem terms_vanish (N : Nat) : ∀ ts, lenOK N ts → md 3 (sumAll N (evL ts)) = 0
  | [], _ => by rw [show sumAll N (evL []) = sumAll N (fun _ => 0) from rfl, sumAll_zero]; rfl
  | t :: ts, ⟨h1, h2⟩ => by
    rw [show sumAll N (evL (t :: ts)) = sumAll N (fun x => evT t x + evL ts x) from rfl, sumAll_add,
      md_add (by decide : 0 < 3), term_vanish N t h1, terms_vanish N ts h2]; rfl

end LibAccCW1

#print axioms LibAccCW1.upd_agree
#print axioms LibAccCW1.upd_top
#print axioms LibAccCW1.upd_ext
#print axioms LibAccCW1.sumAll_congr
#print axioms LibAccCW1.vanish
#print axioms LibAccCW1.sumAll_add
#print axioms LibAccCW1.sumAll_zero
#print axioms LibAccCW1.mem_del
#print axioms LibAccCW1.len_del
#print axioms LibAccCW1.miss
#print axioms LibAccCW1.prodL_agree
#print axioms LibAccCW1.term_vanish
#print axioms LibAccCW1.terms_vanish
