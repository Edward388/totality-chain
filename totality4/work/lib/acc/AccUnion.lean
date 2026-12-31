/-
  lib/acc/AccUnion.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): the union bound over the seed
  tuples of the Razborov–Smolensky polynomials. When every gate of a layer fails on at most a p^(-t) share of the seed
  tuples (AccRSRounds.rounds_fail), the share of tuples on which some gate fails is at most (number of gates) · p^(-t),
  stated without fractions as  p^t · #{bad tuples} ≤ g · p^(n t).
    sumN_mono, cntV_mono, cntT_mono, cntT_add      monotonicity and additivity of the counts
    anyI Bs s        1 when some indicator in Bs is positive at s, else 0;  anyI_le: anyI Bs s ≤ Σ_B B s
    union_cnt        #{s : some B fails} ≤ Σ_B #{s : B fails}
    union_rounds     each B with p^t · #B ≤ p^(n t)  ⇒  p^t · #{some B} ≤ |Bs| · p^(n t)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRSRounds

namespace LibAccUnion
open LibAccRSCount LibAccRSRounds

theorem sumN_mono {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) : ∀ n, sumN n f ≤ sumN n g
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumN_mono h n) (h n)

theorem cntV_mono (p : Nat) : ∀ n {P Q : List Nat → Nat}, (∀ a, P a ≤ Q a) → cntV p n P ≤ cntV p n Q
  | 0, _, _, h => h []
  | n + 1, _, _, h => sumN_mono (fun a => cntV_mono p n (fun as => h (a :: as))) p

theorem cntT_mono (p n : Nat) : ∀ t {P Q : List (List Nat) → Nat}, (∀ a, P a ≤ Q a) → cntT p n t P ≤ cntT p n t Q
  | 0, _, _, h => h []
  | t + 1, _, _, h => cntV_mono p n (fun a => cntT_mono p n t (fun as => h (a :: as)))

theorem cntT_add (p n : Nat) : ∀ t (P Q : List (List Nat) → Nat),
    cntT p n t (fun s => P s + Q s) = cntT p n t P + cntT p n t Q
  | 0, _, _ => rfl
  | t + 1, P, Q => by
    show cntV p n (fun a => cntT p n t (fun as => P (a :: as) + Q (a :: as))) =
      cntV p n (fun a => cntT p n t (fun as => P (a :: as))) + cntV p n (fun a => cntT p n t (fun as => Q (a :: as)))
    rw [cntV_congr p n _ _ (fun a => cntT_add p n t (fun as => P (a :: as)) (fun as => Q (a :: as)))]
    exact cntV_add p n _ _

theorem cntT_zero (p n : Nat) : ∀ t, cntT p n t (fun _ => 0) = 0
  | 0 => rfl
  | t + 1 => by
    show cntV p n (fun _ => cntT p n t (fun _ => 0)) = 0
    rw [cntV_congr p n _ (fun _ => 0) (fun _ => cntT_zero p n t), cntV_const]; exact Nat.mul_zero _

/-- 1 when some indicator is positive. -/
def anyI {α : Type} : List (α → Nat) → α → Nat
  | [], _ => 0
  | B :: Bs, s => match B s with
    | 0 => anyI Bs s
    | _ + 1 => 1

/-- Σ of the indicators. -/
def sumI {α : Type} : List (α → Nat) → α → Nat
  | [], _ => 0
  | B :: Bs, s => B s + sumI Bs s

theorem anyI_le {α : Type} : ∀ (Bs : List (α → Nat)) (s : α), anyI Bs s ≤ sumI Bs s
  | [], _ => Nat.le_refl 0
  | B :: Bs, s => by
    show (match B s with | 0 => anyI Bs s | _ + 1 => 1) ≤ B s + sumI Bs s
    cases B s with
    | zero => show anyI Bs s ≤ 0 + sumI Bs s; rw [Nat.zero_add]; exact anyI_le Bs s
    | succ k => show 1 ≤ k + 1 + sumI Bs s; exact Nat.le_trans (Nat.le_add_left 1 k) (Nat.le_add_right _ _)

/-- Σ_B #B. -/
def sumC (p n t : Nat) : List (List (List Nat) → Nat) → Nat
  | [] => 0
  | B :: Bs => cntT p n t B + sumC p n t Bs

theorem cnt_sumI (p n t : Nat) : ∀ Bs, cntT p n t (sumI Bs) = sumC p n t Bs
  | [] => cntT_zero p n t
  | B :: Bs => by
    show cntT p n t (fun s => B s + sumI Bs s) = cntT p n t B + sumC p n t Bs
    rw [cntT_add, cnt_sumI p n t Bs]

/-- **Union bound.** -/
theorem union_cnt (p n t : Nat) (Bs : List (List (List Nat) → Nat)) : cntT p n t (anyI Bs) ≤ sumC p n t Bs := by
  rw [← cnt_sumI]; exact cntT_mono p n t (anyI_le Bs)

/-- every count has p^t · #B ≤ p^(n t). -/
def AllRare (p n t : Nat) : List (List (List Nat) → Nat) → Prop
  | [] => True
  | B :: Bs => p ^ t * cntT p n t B ≤ p ^ (n * t) ∧ AllRare p n t Bs

theorem sumC_rare (p n t : Nat) : ∀ Bs, AllRare p n t Bs → p ^ t * sumC p n t Bs ≤ Bs.length * p ^ (n * t)
  | [], _ => by show p ^ t * 0 ≤ 0 * p ^ (n * t); rw [Nat.mul_zero, Nat.zero_mul]; exact Nat.le_refl 0
  | B :: Bs, ⟨h1, h2⟩ => by
    have e1 : p ^ t * (cntT p n t B + sumC p n t Bs) = p ^ t * cntT p n t B + p ^ t * sumC p n t Bs := by
      generalize p ^ t = P; generalize cntT p n t B = X; generalize sumC p n t Bs = Y; lib_nat
    have e2 : (Bs.length + 1) * p ^ (n * t) = p ^ (n * t) + Bs.length * p ^ (n * t) := by
      generalize p ^ (n * t) = Q; generalize Bs.length = L; lib_nat
    show p ^ t * (cntT p n t B + sumC p n t Bs) ≤ (Bs.length + 1) * p ^ (n * t)
    rw [e1, e2]; exact Nat.add_le_add h1 (sumC_rare p n t Bs h2)

/-- **Union bound for t-round seeds:** p^t · #{some gate fails} ≤ (number of gates) · p^(n t). -/
theorem union_rounds (p n t : Nat) (Bs : List (List (List Nat) → Nat)) (h : AllRare p n t Bs) :
    p ^ t * cntT p n t (anyI Bs) ≤ Bs.length * p ^ (n * t) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (union_cnt p n t Bs)) (sumC_rare p n t Bs h)

end LibAccUnion

#print axioms LibAccUnion.sumN_mono
#print axioms LibAccUnion.cntT_mono
#print axioms LibAccUnion.cntT_add
#print axioms LibAccUnion.anyI_le
#print axioms LibAccUnion.union_cnt
#print axioms LibAccUnion.sumC_rare
#print axioms LibAccUnion.union_rounds

#print axioms LibAccUnion.cntV_mono
#print axioms LibAccUnion.cntT_zero
#print axioms LibAccUnion.cnt_sumI
