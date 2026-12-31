/-
  lib/acc/AccOrApxPoly3.lean — T46 shared library (round 1457): the approximator of AccOrApx3 as an F_3 polynomial
  of degree at most 2t. For subsets R_1..R_t of [n] let q = 1 - prod_j (1 - (sum_{i in R_j} x_i)^2), written as a
  list of signed monotone monomials of length n (qT). Over F_3, d^2 = [d /= 0], so q(x) = [some sum is nonzero]
  (tv_qT), every monomial of q has at most 2t variables (qT_deg), q is right at the zero input (qT_zero) and at every
  nonzero x where the tuple does not err (qT_or). With AccOrApx3.apx_exists: OR_n agrees with an F_3 polynomial of
  degree <= 2t on all inputs except at most (2^n - 1)/2^t (or_poly_apx).
    zeroV, lin, tv_lin, oneT, negT, oneMinus, prodT, qT
    tv_qT, qT_len, qT_deg, qT_zero, qT_or, or_poly_apx
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrApx3

namespace LibAccOrApxPoly3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfOr LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccSubsetSum3 LibAccOrApx3

def zeroV : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeroV n

theorem len_zeroV : ∀ n, (zeroV n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zeroV n)

theorem ones_zeroV : ∀ n, ones (zeroV n) = 0
  | 0 => rfl
  | n + 1 => ones_zeroV n

theorem le_zeroV : ∀ x : List Bool, leL (zeroV x.length) x = true
  | [] => rfl
  | false :: x => le_zeroV x
  | true :: x => le_zeroV x

/-- the linear form sum_{i in R} x_i. -/
def lin : List Bool → List Tm
  | [] => []
  | false :: R => mapT false false (lin R)
  | true :: R => (.z1, true :: zeroV R.length) :: mapT false false (lin R)

theorem tv_lin : ∀ (R x : List Bool), R.length = x.length → tv x (lin R) = dot R x
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: R, b :: x, h => by
    show tv (b :: x) (mapT false false (lin R)) = dot R x
    rw [tv_mapF, tv_lin R x (Nat.succ.inj h)]; rfl
  | true :: R, b :: x, h => by
    have hl : R.length = x.length := Nat.succ.inj h
    show add3 (mul3 .z1 (b3 (leL (true :: zeroV R.length) (b :: x)))) (tv (b :: x) (mapT false false (lin R))) =
      add3 (b3 b) (dot R x)
    rw [tv_mapF, tv_lin R x hl, hl]
    have e : leL (true :: zeroV x.length) (b :: x) = (b && leL (zeroV x.length) x) := by cases b <;> rfl
    rw [e, le_zeroV]
    cases b <;> rfl

theorem lin_len : ∀ (R : List Bool) (s : Tm), s ∈ lin R → s.2.length = R.length
  | [], _, h => absurd h List.not_mem_nil
  | false :: R, s, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h
    rw [e]; exact congrArg Nat.succ (lin_len R u hu)
  | true :: R, s, h => by
    cases h with
    | head => exact congrArg Nat.succ (len_zeroV R.length)
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h'
      rw [e]; exact congrArg Nat.succ (lin_len R u hu)

theorem lin_deg : ∀ (R : List Bool) (s : Tm), s ∈ lin R → ones s.2 ≤ 1
  | [], _, h => absurd h List.not_mem_nil
  | false :: R, s, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h
    rw [e]; exact lin_deg R u hu
  | true :: R, s, h => by
    cases h with
    | head => show ones (zeroV R.length) + 1 ≤ 1; rw [ones_zeroV]; exact Nat.le_refl 1
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h'
      rw [e]; exact lin_deg R u hu

def oneT (n : Nat) : List Tm := [(.z1, zeroV n)]

def negT : List Tm → List Tm
  | [] => []
  | s :: T => (neg3 s.1, s.2) :: negT T

theorem tv_negT (x : List Bool) : ∀ T : List Tm, tv x (negT T) = neg3 (tv x T)
  | [] => rfl
  | s :: T => by
    show add3 (mul3 (neg3 s.1) (b3 (leL s.2 x))) (tv x (negT T)) = neg3 (add3 (mul3 s.1 (b3 (leL s.2 x))) (tv x T))
    rw [tv_negT x T]
    cases s.1 <;> cases leL s.2 x <;> cases tv x T <;> rfl

theorem negT_mem (s : Tm) : ∀ T : List Tm, s ∈ negT T → Exists fun u => u ∈ T ∧ s.2 = u.2
  | [], h => absurd h List.not_mem_nil
  | u :: T, h => by
    cases h with
    | head => exact ⟨u, List.Mem.head T, rfl⟩
    | tail _ h' =>
      obtain ⟨v, hv, e⟩ := negT_mem s T h'
      exact ⟨v, List.Mem.tail u hv, e⟩

def oneMinus (n : Nat) (T : List Tm) : List Tm := oneT n ++ negT T

theorem tv_oneMinus (x : List Bool) (T : List Tm) : tv x (oneMinus x.length T) = add3 .z1 (neg3 (tv x T)) := by
  show tv x ((Z3.z1, zeroV x.length) :: negT T) = _
  show add3 (mul3 .z1 (b3 (leL (zeroV x.length) x))) (tv x (negT T)) = _
  rw [le_zeroV, tv_negT]; rfl

/-- P(property) holds for all monomials of oneMinus n T when it holds for zeroV n and for T. -/
theorem oneMinus_mem (n : Nat) (T : List Tm) (P : List Bool → Prop) (h0 : P (zeroV n)) (hT : ∀ s, s ∈ T → P s.2) :
    ∀ s, s ∈ oneMinus n T → P s.2 := fun s hs => by
  cases hs with
  | head => exact h0
  | tail _ h' =>
    obtain ⟨u, hu, e⟩ := negT_mem s T h'
    rw [e]; exact hT u hu

def factor (n : Nat) (R : List Bool) : List Tm := oneMinus n (pairsT (lin R) (lin R))

def prodT (n : Nat) : List (List Bool) → List Tm
  | [] => oneT n
  | R :: Rs => pairsT (prodT n Rs) (factor n R)

def qT (n : Nat) (Rs : List (List Bool)) : List Tm := oneMinus n (prodT n Rs)

theorem sq_ind (d : Z3) : add3 .z1 (neg3 (mul3 d d)) = b3 (eq3 d .z0) := by cases d <;> rfl

theorem factor_len (n : Nat) (R : List Bool) (hR : R.length = n) : ∀ s, s ∈ factor n R → s.2.length = n :=
  oneMinus_mem n _ (fun m => m.length = n) (len_zeroV n) (fun s hs => by
    have hl : ∀ s, s ∈ lin R → s.2.length = n := fun s hs => (lin_len R s hs).trans hR
    exact pairsT_len n (lin R) hl (lin R) hl s hs)

theorem tv_factor (x R : List Bool) (hR : R.length = x.length) : tv x (factor x.length R) = b3 (eq3 (dot R x) .z0) := by
  show tv x (oneMinus x.length (pairsT (lin R) (lin R))) = _
  have hl : ∀ s, s ∈ lin R → s.2.length = x.length := fun s hs => (lin_len R s hs).trans hR
  rw [tv_oneMinus, tv_pairsT x (lin R) hl (lin R) hl, tv_lin R x hR, sq_ind]

theorem prodT_len (n : Nat) : ∀ Rs : List (List Bool), (∀ R, R ∈ Rs → R.length = n) → ∀ s, s ∈ prodT n Rs → s.2.length = n
  | [], _, s, h => by
    cases h with
    | head => exact len_zeroV n
    | tail _ h' => exact absurd h' List.not_mem_nil
  | R :: Rs, hR, s, h =>
    pairsT_len n (prodT n Rs) (prodT_len n Rs (fun R' h' => hR R' (List.Mem.tail R h')))
      (factor n R) (factor_len n R (hR R (List.Mem.head Rs))) s h

theorem tv_prodT (x : List Bool) : ∀ Rs : List (List Bool), (∀ R, R ∈ Rs → R.length = x.length) →
    tv x (prodT x.length Rs) = b3 (allZ Rs x)
  | [], _ => by
    show add3 (mul3 .z1 (b3 (leL (zeroV x.length) x))) .z0 = b3 true
    rw [le_zeroV]; rfl
  | R :: Rs, hR => by
    have hR' : ∀ R', R' ∈ Rs → R'.length = x.length := fun R' h' => hR R' (List.Mem.tail R h')
    have h1 : ∀ s, s ∈ prodT x.length Rs → s.2.length = x.length := prodT_len x.length Rs hR'
    have h2 : ∀ s, s ∈ factor x.length R → s.2.length = x.length := factor_len x.length R (hR R (List.Mem.head Rs))
    show tv x (pairsT (prodT x.length Rs) (factor x.length R)) = b3 (eq3 (dot R x) .z0 && allZ Rs x)
    rw [tv_pairsT x _ h1 _ h2, tv_factor x R (hR R (List.Mem.head Rs)), tv_prodT x Rs hR', mul_b3]

/-- **the approximator as a polynomial: q(x) = [some subset sum is nonzero mod 3].** -/
theorem tv_qT (x : List Bool) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = x.length) :
    tv x (qT x.length Rs) = b3 (!(allZ Rs x)) := by
  show tv x (oneMinus x.length (prodT x.length Rs)) = _
  rw [tv_oneMinus, tv_prodT x Rs hR]
  cases allZ Rs x <;> rfl

theorem qT_len (n : Nat) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = n) : ∀ s, s ∈ qT n Rs → s.2.length = n :=
  oneMinus_mem n _ (fun m => m.length = n) (len_zeroV n) (prodT_len n Rs hR)

theorem factor_deg (n : Nat) (R : List Bool) : ∀ s, s ∈ factor n R → ones s.2 ≤ 2 :=
  oneMinus_mem n _ (fun m => ones m ≤ 2) (by show ones (zeroV n) ≤ 2; rw [ones_zeroV]; exact Nat.zero_le 2)
    (fun s hs => pairsT_deg 1 1 (lin R) (lin_deg R) (lin R) (lin_deg R) s hs)

theorem prodT_deg (n : Nat) : ∀ Rs : List (List Bool), ∀ s, s ∈ prodT n Rs → ones s.2 ≤ Rs.length + Rs.length
  | [], s, h => by
    cases h with
    | head => show ones (zeroV n) ≤ 0; rw [ones_zeroV]; exact Nat.le_refl 0
    | tail _ h' => exact absurd h' List.not_mem_nil
  | R :: Rs, s, h => by
    have := pairsT_deg 2 (Rs.length + Rs.length) (prodT n Rs) (prodT_deg n Rs) (factor n R) (factor_deg n R) s h
    have e : 2 + (Rs.length + Rs.length) = Rs.length + 1 + (Rs.length + 1) := by
      generalize Rs.length = m; lib_nat
    rw [e] at this; exact this

/-- **q has degree at most 2t.** -/
theorem qT_deg (n : Nat) (Rs : List (List Bool)) : ∀ s, s ∈ qT n Rs → ones s.2 ≤ Rs.length + Rs.length :=
  oneMinus_mem n _ (fun m => ones m ≤ Rs.length + Rs.length) (by show ones (zeroV n) ≤ _; rw [ones_zeroV]; exact Nat.zero_le _)
    (prodT_deg n Rs)

theorem dot_zero : ∀ (R x : List Bool), orL x = false → dot R x = .z0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | false :: R, b :: x, h => by
    cases b with
    | false => exact dot_zero R x h
    | true => exact Bool.noConfusion h
  | true :: R, b :: x, h => by
    cases b with
    | false => show add3 .z0 (dot R x) = .z0; rw [dot_zero R x h]; rfl
    | true => exact Bool.noConfusion h

theorem allZ_zero (x : List Bool) (h : orL x = false) : ∀ Rs : List (List Bool), allZ Rs x = true
  | [] => rfl
  | R :: Rs => by
    show (eq3 (dot R x) .z0 && allZ Rs x) = true
    rw [dot_zero R x h, allZ_zero x h Rs]; rfl

/-- q is right at the zero input. -/
theorem qT_zero (x : List Bool) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = x.length) (h : orL x = false) :
    tv x (qT x.length Rs) = b3 (orL x) := by
  rw [tv_qT x Rs hR, allZ_zero x h Rs, h]; rfl

/-- q is right at a nonzero x where the tuple does not err. -/
theorem qT_or (x : List Bool) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = x.length) (h : orL x = true)
    (hz : allZ Rs x = false) : tv x (qT x.length Rs) = b3 (orL x) := by
  rw [tv_qT x Rs hR, hz, h]; rfl

theorem consAll_mem (R : List Bool) (Rs : List (List Bool)) : ∀ T, Rs ∈ consAll R T → Exists fun Ss => Ss ∈ T ∧ Rs = R :: Ss
  | [], h => absurd h List.not_mem_nil
  | Ss :: T, h => by
    cases h with
    | head => exact ⟨Ss, List.Mem.head T, rfl⟩
    | tail _ h' =>
      obtain ⟨U, hU, e⟩ := consAll_mem R Rs T h'
      exact ⟨U, List.Mem.tail Ss hU, e⟩

theorem memL_app_inv (Rs : List (List Bool)) : ∀ A B : List (List (List Bool)), Rs ∈ A ++ B → Rs ∈ A ∨ Rs ∈ B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ h' =>
      cases memL_app_inv Rs A B h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h1 => exact Or.inr h1

theorem flat_mem (T : List (List (List Bool))) (Rs : List (List Bool)) : ∀ A : List (List Bool), Rs ∈ flat T A →
    Exists fun R => R ∈ A ∧ Exists fun Ss => Ss ∈ T ∧ Rs = R :: Ss
  | [], h => absurd h List.not_mem_nil
  | R :: A, h => by
    cases memL_app_inv Rs _ _ h with
    | inl h1 =>
      obtain ⟨Ss, hS, e⟩ := consAll_mem R Rs T h1
      exact ⟨R, List.Mem.head A, Ss, hS, e⟩
    | inr h1 =>
      obtain ⟨R', hR', rest⟩ := flat_mem T Rs A h1
      exact ⟨R', List.Mem.tail R hR', rest⟩

/-- tuples have t entries, each of length n. -/
theorem tuples_prop (n : Nat) : ∀ t, ∀ Rs, Rs ∈ tuples n t → Rs.length = t ∧ ∀ R, R ∈ Rs → R.length = n
  | 0, Rs, h => by
    cases h with
    | head => exact ⟨rfl, fun _ h' => absurd h' List.not_mem_nil⟩
    | tail _ h' => exact absurd h' List.not_mem_nil
  | t + 1, Rs, h => by
    obtain ⟨R, hR, Ss, hS, e⟩ := flat_mem (tuples n t) Rs (allV n) h
    rw [e]
    have ih := tuples_prop n t Ss hS
    refine ⟨congrArg Nat.succ ih.1, fun R' h' => ?_⟩
    cases h' with
    | head => exact len_mem_all n R hR
    | tail _ h'' => exact ih.2 R' h''

/-- **OR_n is approximated by an F_3 polynomial of degree at most 2t, wrong on at most (2^n - 1)/2^t inputs.** -/
theorem or_poly_apx (n t : Nat) : Exists fun Rs : List (List Bool) =>
    (∀ s, s ∈ qT n Rs → s.2.length = n) ∧ (∀ s, s ∈ qT n Rs → ones s.2 ≤ t + t) ∧
    (∀ x : List Bool, x.length = n → allZ Rs x = false ∨ orL x = false → tv x (qT n Rs) = b3 (orL x)) ∧
    2 ^ t * errs n Rs ≤ (nzV n).length := by
  obtain ⟨Rs, hRs, he⟩ := apx_exists n t
  have p := tuples_prop n t Rs hRs
  refine ⟨Rs, qT_len n Rs p.2, fun s hs => by have := qT_deg n Rs s hs; rw [p.1] at this; exact this, fun x hx hc => ?_, he⟩
  have hR : ∀ R, R ∈ Rs → R.length = x.length := fun R h => (p.2 R h).trans hx.symm
  rw [← hx]
  cases hc with
  | inr h0 => exact qT_zero x Rs hR h0
  | inl hz =>
    cases ho : orL x with
    | false => rw [← ho]; exact qT_zero x Rs hR ho
    | true => rw [← ho]; exact qT_or x Rs hR ho hz

end LibAccOrApxPoly3

#print axioms LibAccOrApxPoly3.len_zeroV
#print axioms LibAccOrApxPoly3.ones_zeroV
#print axioms LibAccOrApxPoly3.le_zeroV
#print axioms LibAccOrApxPoly3.tv_lin
#print axioms LibAccOrApxPoly3.lin_len
#print axioms LibAccOrApxPoly3.lin_deg
#print axioms LibAccOrApxPoly3.tv_negT
#print axioms LibAccOrApxPoly3.negT_mem
#print axioms LibAccOrApxPoly3.tv_oneMinus
#print axioms LibAccOrApxPoly3.oneMinus_mem
#print axioms LibAccOrApxPoly3.sq_ind
#print axioms LibAccOrApxPoly3.factor_len
#print axioms LibAccOrApxPoly3.tv_factor
#print axioms LibAccOrApxPoly3.prodT_len
#print axioms LibAccOrApxPoly3.tv_prodT
#print axioms LibAccOrApxPoly3.tv_qT
#print axioms LibAccOrApxPoly3.qT_len
#print axioms LibAccOrApxPoly3.factor_deg
#print axioms LibAccOrApxPoly3.prodT_deg
#print axioms LibAccOrApxPoly3.qT_deg
#print axioms LibAccOrApxPoly3.dot_zero
#print axioms LibAccOrApxPoly3.allZ_zero
#print axioms LibAccOrApxPoly3.qT_zero
#print axioms LibAccOrApxPoly3.qT_or
#print axioms LibAccOrApxPoly3.consAll_mem
#print axioms LibAccOrApxPoly3.memL_app_inv
#print axioms LibAccOrApxPoly3.flat_mem
#print axioms LibAccOrApxPoly3.tuples_prop
#print axioms LibAccOrApxPoly3.or_poly_apx
