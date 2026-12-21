/-
  lib/acc/AccMcspSmallAnti.lean — T46 shared library, P vs NP cell 5' (S5, GoodW route g1 in work/PNP_MAG.md): the counting
  step behind small anti-checkers. Averaging: if, summed over the "obstacles" g, the number of candidates Y that g spoils
  is below the number of candidates, some candidate is spoiled by none (avg_good). Tuples: the k-tuples over a point list P
  number |P|^k (len_tup), and those with every coordinate passing a test q number (#q-points)^k (cnt_tup). Together:
  if Σ_g (#points where g agrees with T)^k < |P|^k, some k-tuple of points refutes every g (small_anti) — with every g at
  distance ≥ δ·N from T this needs |forms|·(1−δ)^k < 1, i.e. k ≈ ln|forms|/δ = O(s log s / δ).
    cntL, avg_good                averaging over a finite candidate list
    tup, len_tup, cnt_tup         k-tuples and their counts
    hitT, small_anti
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspAnti

namespace LibAccMcspSmallAnti
open LibAccMcsp LibAccMcspAnti

/-- number of list elements passing p. -/
def cntL {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | a :: l => cntL p l + (if p a = true then 1 else 0)

def sumG {G : Type} (w : G → Nat) : List G → Nat
  | [] => 0
  | g :: gs => w g + sumG w gs

theorem cnt_le_len {A : Type} (p : A → Bool) : ∀ l : List A, cntL p l ≤ lenX l
  | [] => Nat.le_refl 0
  | a :: l => by
    show cntL p l + (if p a = true then 1 else 0) ≤ lenX l + 1
    have h := cnt_le_len p l
    cases p a with
    | true => exact Nat.succ_le_succ h
    | false => exact Nat.le_trans h (Nat.le_succ _)

/-- the candidates spoiled by some obstacle are at most the sum of the per-obstacle counts. -/
def anyBad {A G : Type} (bad : G → A → Bool) (gs : List G) (a : A) : Bool := anyL (fun g => bad g a) gs

theorem cnt_or {A : Type} (p q : A → Bool) : ∀ l : List A, cntL (fun a => p a || q a) l ≤ cntL p l + cntL q l
  | [] => Nat.le_refl 0
  | a :: l => by
    show cntL (fun a => p a || q a) l + (if (p a || q a) = true then 1 else 0) ≤
      (cntL p l + (if p a = true then 1 else 0)) + (cntL q l + (if q a = true then 1 else 0))
    have h := cnt_or p q l
    generalize cntL (fun a => p a || q a) l = x at h
    generalize cntL p l = y at h; generalize cntL q l = z at h
    cases p a <;> cases q a
    · show x + 0 ≤ (y + 0) + (z + 0); rw [Nat.add_zero, Nat.add_zero, Nat.add_zero]; exact h
    · show x + 1 ≤ (y + 0) + (z + 1); have : (y + 0) + (z + 1) = (y + z) + 1 := by lib_nat
      rw [this]; exact Nat.succ_le_succ h
    · show x + 1 ≤ (y + 1) + (z + 0); have : (y + 1) + (z + 0) = (y + z) + 1 := by lib_nat
      rw [this]; exact Nat.succ_le_succ h
    · show x + 1 ≤ (y + 1) + (z + 1); have : (y + 1) + (z + 1) = (y + z) + 1 + 1 := by lib_nat
      rw [this]; exact Nat.le_succ_of_le (Nat.succ_le_succ h)

theorem cnt_any {A G : Type} (bad : G → A → Bool) (l : List A) :
    ∀ gs, cntL (anyBad bad gs) l ≤ sumG (fun g => cntL (bad g) l) gs
  | [] => by
    have : ∀ l : List A, cntL (anyBad bad ([] : List G)) l = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => show cntL _ l + (if false = true then 1 else 0) = 0; rw [ih]; rfl
    rw [this]; exact Nat.le_refl 0
  | g :: gs => Nat.le_trans (cnt_or (bad g) (anyBad bad gs) l) (Nat.add_le_add_left (cnt_any bad l gs) _)

theorem exists_not {A : Type} (p : A → Bool) : ∀ l : List A, cntL p l < lenX l → ∃ a, Mem a l ∧ p a = false
  | [], h => absurd h (Nat.lt_irrefl 0)
  | a :: l, h => by
    cases hp : p a with
    | false => exact ⟨a, Or.inl rfl, hp⟩
    | true =>
      have h' : cntL p l + (if p a = true then 1 else 0) < lenX l + 1 := h
      rw [hp] at h'
      match exists_not p l (Nat.lt_of_succ_lt_succ h') with
      | ⟨b, hb, hb'⟩ => exact ⟨b, Or.inr hb, hb'⟩

/-- **Averaging: few spoiled candidates in total ⇒ an unspoiled candidate.** -/
theorem avg_good {A G : Type} (bad : G → A → Bool) (gs : List G) (l : List A)
    (h : sumG (fun g => cntL (bad g) l) gs < lenX l) : ∃ a, Mem a l ∧ ∀ g, Mem g gs → bad g a = false := by
  match exists_not (anyBad bad gs) l (Nat.lt_of_le_of_lt (cnt_any bad l gs) h) with
  | ⟨a, ha, hn⟩ => exact ⟨a, ha, fun g hg => by
      cases hb : bad g a with
      | false => rfl
      | true =>
        have : anyBad bad gs a = true := any_of (fun g => bad g a) g hb gs hg
        rw [this] at hn; exact nomatch hn⟩

/-- k-tuples over P. -/
def consEach {A : Type} (a : A) : List (List A) → List (List A)
  | [] => []
  | t :: ts => (a :: t) :: consEach a ts

def tupS {A : Type} (ts : List (List A)) : List A → List (List A)
  | [] => []
  | a :: P => consEach a ts ++ tupS ts P

def tup {A : Type} (P : List A) : Nat → List (List A)
  | 0 => [[]]
  | k + 1 => tupS (tup P k) P

theorem lenX_app {A : Type} : ∀ l m : List A, lenX (l ++ m) = lenX l + lenX m
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show lenX (l ++ m) + 1 = (lenX l + 1) + lenX m
    rw [lenX_app l m]; generalize lenX l = a; generalize lenX m = b; lib_nat

theorem cnt_app {A : Type} (p : A → Bool) : ∀ l m : List A, cntL p (l ++ m) = cntL p l + cntL p m
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show cntL p (l ++ m) + _ = (cntL p l + _) + cntL p m
    rw [cnt_app p l m]; generalize cntL p l = x; generalize cntL p m = y
    generalize (if p a = true then 1 else 0) = z; lib_nat

/-- all coordinates pass q. -/
def allT {A : Type} (q : A → Bool) (t : List A) : Bool := allL q t

theorem cnt_cons_each {A : Type} (q : A → Bool) (a : A) : ∀ ts : List (List A),
    cntL (allT q) (consEach a ts) = (if q a = true then cntL (allT q) ts else 0)
  | [] => by cases q a <;> rfl
  | t :: ts => by
    show cntL (allT q) (consEach a ts) + (if (q a && allL q t) = true then 1 else 0) = _
    rw [cnt_cons_each q a ts]
    cases q a with
    | true => rfl
    | false => rfl

theorem len_cons_each {A : Type} (a : A) : ∀ ts : List (List A), lenX (consEach a ts) = lenX ts
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (len_cons_each a ts)

theorem cnt_tupS {A : Type} (q : A → Bool) (ts : List (List A)) :
    ∀ P, cntL (allT q) (tupS ts P) = cntL q P * cntL (allT q) ts
  | [] => (Nat.zero_mul _).symm
  | a :: P => by
    show cntL (allT q) (consEach a ts ++ tupS ts P) = (cntL q P + (if q a = true then 1 else 0)) * cntL (allT q) ts
    rw [cnt_app, cnt_cons_each, cnt_tupS q ts P]
    cases q a with
    | true =>
      show cntL (allT q) ts + cntL q P * cntL (allT q) ts = (cntL q P + 1) * cntL (allT q) ts
      generalize cntL (allT q) ts = x; generalize cntL q P = y; lib_nat
    | false =>
      show 0 + cntL q P * cntL (allT q) ts = (cntL q P + 0) * cntL (allT q) ts
      rw [Nat.zero_add, Nat.add_zero]

theorem len_tupS {A : Type} (ts : List (List A)) : ∀ P, lenX (tupS ts P) = lenX P * lenX ts
  | [] => (Nat.zero_mul _).symm
  | a :: P => by
    show lenX (consEach a ts ++ tupS ts P) = (lenX P + 1) * lenX ts
    rw [lenX_app, len_cons_each, len_tupS ts P]
    generalize lenX ts = x; generalize lenX P = y; lib_nat

/-- **(#q-points)^k tuples have all coordinates passing q.** -/
theorem cnt_tup {A : Type} (q : A → Bool) (P : List A) : ∀ k, cntL (allT q) (tup P k) = cntL q P ^ k
  | 0 => rfl
  | k + 1 => by
    show cntL (allT q) (tupS (tup P k) P) = cntL q P ^ k * cntL q P
    rw [cnt_tupS, cnt_tup q P k]; exact Nat.mul_comm _ _

/-- **|P|^k tuples.** -/
theorem len_tup {A : Type} (P : List A) : ∀ k, lenX (tup P k) = lenX P ^ k
  | 0 => rfl
  | k + 1 => by
    show lenX (tupS (tup P k) P) = lenX P ^ k * lenX P
    rw [len_tupS, len_tup P k]; exact Nat.mul_comm _ _

/-- the points where g agrees with T. -/
def agreeP (T : List Bool → Bool) (f : BF) (a : List Bool) : Bool := !neqP T f a

theorem allT_refutes (T : List Bool → Bool) (f : BF) : ∀ Y, allT (agreeP T f) Y = false → refutes T Y f = true
  | [], h => nomatch h
  | a :: Y, h => by
    cases hn : neqP T f a with
    | true => exact refutes_head T Y a f hn
    | false =>
      have h' : (agreeP T f a && allL (agreeP T f) Y) = false := h
      have ha : agreeP T f a = true := by show (!neqP T f a) = true; rw [hn]; rfl
      rw [ha] at h'
      exact refutes_cons T Y a f (allT_refutes T f Y h')

/-- **Small anti-checkers by counting**: if Σ_f (#n-bit points where f agrees with T)^k < (2^n)^k, some k-tuple of n-bit
points refutes every formula of size ≤ s, so (anti_sound) certifies T ∉ MCSP[s] with k points. -/
theorem small_anti (n s k : Nat) (T : List Bool → Bool)
    (h : sumG (fun f => cntL (agreeP T f) (bitsL n) ^ k) (formsB n s) < lenX (bitsL n) ^ k) :
    ∃ Y, Mem Y (tup (bitsL n) k) ∧ antiB n s T Y = true := by
  have h' : sumG (fun f => cntL (allT (agreeP T f)) (tup (bitsL n) k)) (formsB n s) < lenX (tup (bitsL n) k) := by
    rw [len_tup]
    have e : ∀ fs : List BF, sumG (fun f => cntL (allT (agreeP T f)) (tup (bitsL n) k)) fs
        = sumG (fun f => cntL (agreeP T f) (bitsL n) ^ k) fs := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih =>
        show cntL (allT (agreeP T f)) (tup (bitsL n) k) + _ = cntL (agreeP T f) (bitsL n) ^ k + _
        rw [ih, cnt_tup]
    rw [e]; exact h
  match avg_good (fun f Y => allT (agreeP T f) Y) (formsB n s) (tup (bitsL n) k) h' with
  | ⟨Y, hY, hg⟩ => exact ⟨Y, hY, all_of _ _ (fun f hf => allT_refutes T f Y (hg f hf))⟩

end LibAccMcspSmallAnti

#print axioms LibAccMcspSmallAnti.cnt_le_len
#print axioms LibAccMcspSmallAnti.cnt_or
#print axioms LibAccMcspSmallAnti.cnt_any
#print axioms LibAccMcspSmallAnti.exists_not
#print axioms LibAccMcspSmallAnti.avg_good
#print axioms LibAccMcspSmallAnti.lenX_app
#print axioms LibAccMcspSmallAnti.cnt_app
#print axioms LibAccMcspSmallAnti.cnt_cons_each
#print axioms LibAccMcspSmallAnti.len_cons_each
#print axioms LibAccMcspSmallAnti.cnt_tupS
#print axioms LibAccMcspSmallAnti.len_tupS
#print axioms LibAccMcspSmallAnti.cnt_tup
#print axioms LibAccMcspSmallAnti.len_tup
#print axioms LibAccMcspSmallAnti.allT_refutes
#print axioms LibAccMcspSmallAnti.small_anti
