/-
  lib/acc/AccJohnson1.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification step (J3), part 1: agreement
  profiles. For codewords Cs and a word w (all of length N), prof Cs w lists, position by position, how many codewords
  agree with w there. Its sum is the total agreement Σ_c agr(c, w) (sum_prof); its sum of squares is the double sum
  Σ_{c,c'} agr3(c, c', w) of triple agreements (sq_prof); and for binary words
  2·agr3(a, b, w) + N = agr(a, w) + agr(b, w) + agr(a, b) (agr3_id). Natural numbers only.
    eqb, agr, agr3, colCnt, prof, sumN, sqN, rowS, dbl, crossN, sum_prof, cross_prof, sq_prof, agr3_id, amgm, cs_nat
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLineDeg

namespace LibAccJohnson1

def eqb (a b : Bool) : Nat := match a, b with
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 1

def agr : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => eqb a b + agr as bs

def agr3 : List Bool → List Bool → List Bool → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | a :: as, b :: bs, w :: ws => eqb a w * eqb b w + agr3 as bs ws

def hdC : List Bool → Bool
  | [] => false
  | b :: _ => b

def tlC : List Bool → List Bool
  | [] => []
  | _ :: bs => bs

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => a + sumN l

def sqN : List Nat → Nat
  | [] => 0
  | a :: l => a * a + sqN l

def mapT : List (List Bool) → List (List Bool)
  | [] => []
  | c :: Cs => tlC c :: mapT Cs

def colCnt (b : Bool) : List (List Bool) → Nat
  | [] => 0
  | c :: Cs => eqb (hdC c) b + colCnt b Cs

def prof (Cs : List (List Bool)) : List Bool → List Nat
  | [] => []
  | b :: w => colCnt b Cs :: prof (mapT Cs) w

def sumAgr (w : List Bool) : List (List Bool) → Nat
  | [] => 0
  | c :: Cs => agr c w + sumAgr w Cs

def AllLen (N : Nat) : List (List Bool) → Prop
  | [] => True
  | c :: Cs => c.length = N ∧ AllLen N Cs

theorem agr_cons (a b : Bool) (as bs : List Bool) : agr (a :: as) (b :: bs) = eqb a b + agr as bs := rfl

theorem sumAgr_step (b : Bool) (w : List Bool) : ∀ Cs : List (List Bool), AllLen (w.length + 1) Cs →
    sumAgr (b :: w) Cs = colCnt b Cs + sumAgr w (mapT Cs)
  | [], _ => rfl
  | c :: Cs, ⟨hc, hs⟩ => by
    have ih := sumAgr_step b w Cs hs
    match c, hc with
    | x :: c', _ =>
      show (eqb x b + agr c' w) + sumAgr (b :: w) Cs = (eqb x b + colCnt b Cs) + (agr c' w + sumAgr w (mapT Cs))
      rw [ih]; generalize eqb x b = u; generalize agr c' w = v; generalize colCnt b Cs = s; generalize sumAgr w (mapT Cs) = t; lib_nat

theorem allLen_tl (n : Nat) : ∀ Cs : List (List Bool), AllLen (n + 1) Cs → AllLen n (mapT Cs)
  | [], _ => trivial
  | c :: Cs, ⟨hc, hs⟩ => by
    match c, hc with
    | _ :: c', hc => exact ⟨Nat.succ.inj hc, allLen_tl n Cs hs⟩

theorem sumAgr_nil : ∀ Cs : List (List Bool), sumAgr [] Cs = 0
  | [] => rfl
  | c :: Cs => by
    show agr c [] + sumAgr [] Cs = 0
    rw [sumAgr_nil Cs]
    cases c <;> rfl

/-- **The profile sums to the total agreement.** -/
theorem sum_prof : ∀ (w : List Bool) (Cs : List (List Bool)), AllLen w.length Cs → sumN (prof Cs w) = sumAgr w Cs
  | [], Cs, _ => (sumAgr_nil Cs).symm
  | b :: w, Cs, h => by
    show colCnt b Cs + sumN (prof (mapT Cs) w) = sumAgr (b :: w) Cs
    rw [sumAgr_step b w Cs h, sum_prof w (mapT Cs) (allLen_tl w.length Cs h)]

def rowS (w c : List Bool) : List (List Bool) → Nat
  | [] => 0
  | d :: Ds => agr3 c d w + rowS w c Ds

def dbl (w : List Bool) (Ds : List (List Bool)) : List (List Bool) → Nat
  | [] => 0
  | c :: Cs => rowS w c Ds + dbl w Ds Cs

def crossN : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: l, b :: m => a * b + crossN l m

theorem rowS_step (b x : Bool) (w c : List Bool) : ∀ Ds : List (List Bool), AllLen (w.length + 1) Ds →
    rowS (b :: w) (x :: c) Ds = eqb x b * colCnt b Ds + rowS w c (mapT Ds)
  | [], _ => by show 0 = eqb x b * 0 + 0; generalize eqb x b = u; lib_nat
  | d :: Ds, ⟨hd, hs⟩ => by
    have ih := rowS_step b x w c Ds hs
    match d, hd with
    | y :: d', _ =>
      show (eqb x b * eqb y b + agr3 c d' w) + rowS (b :: w) (x :: c) Ds
        = eqb x b * (eqb y b + colCnt b Ds) + (agr3 c d' w + rowS w c (mapT Ds))
      rw [ih]
      generalize eqb x b = u; generalize eqb y b = v; generalize agr3 c d' w = a; generalize colCnt b Ds = s
      generalize rowS w c (mapT Ds) = t; lib_nat

theorem dbl_step (b : Bool) (w : List Bool) (Ds : List (List Bool)) (hD : AllLen (w.length + 1) Ds) :
    ∀ Cs : List (List Bool), AllLen (w.length + 1) Cs →
    dbl (b :: w) Ds Cs = colCnt b Cs * colCnt b Ds + dbl w (mapT Ds) (mapT Cs)
  | [], _ => by show 0 = 0 * colCnt b Ds + 0; generalize colCnt b Ds = u; lib_nat
  | c :: Cs, ⟨hc, hs⟩ => by
    have ih := dbl_step b w Ds hD Cs hs
    match c, hc with
    | x :: c', _ =>
      show rowS (b :: w) (x :: c') Ds + dbl (b :: w) Ds Cs
        = (eqb x b + colCnt b Cs) * colCnt b Ds + (rowS w c' (mapT Ds) + dbl w (mapT Ds) (mapT Cs))
      rw [ih, rowS_step b x w c' Ds hD]
      generalize eqb x b = u; generalize colCnt b Cs = s; generalize colCnt b Ds = v
      generalize rowS w c' (mapT Ds) = a; generalize dbl w (mapT Ds) (mapT Cs) = t; lib_nat

theorem dbl_nil (Ds : List (List Bool)) : ∀ Cs : List (List Bool), dbl [] Ds Cs = 0
  | [] => rfl
  | c :: Cs => by
    have r : ∀ Es : List (List Bool), rowS [] c Es = 0 := by
      intro Es
      induction Es with
      | nil => rfl
      | cons d Es ih =>
        show agr3 c d [] + rowS [] c Es = 0
        rw [ih]
        match c, d with
        | [], _ => rfl
        | _ :: _, [] => rfl
        | _ :: _, _ :: _ => rfl
    show rowS [] c Ds + dbl [] Ds Cs = 0
    rw [r Ds, dbl_nil Ds Cs]

/-- **Cross products of profiles are the double sums of triple agreements.** -/
theorem cross_prof : ∀ (w : List Bool) (Cs Ds : List (List Bool)), AllLen w.length Cs → AllLen w.length Ds →
    crossN (prof Cs w) (prof Ds w) = dbl w Ds Cs
  | [], Cs, Ds, _, _ => (dbl_nil Ds Cs).symm
  | b :: w, Cs, Ds, hC, hD => by
    show colCnt b Cs * colCnt b Ds + crossN (prof (mapT Cs) w) (prof (mapT Ds) w) = dbl (b :: w) Ds Cs
    rw [dbl_step b w Ds hD Cs hC, cross_prof w (mapT Cs) (mapT Ds) (allLen_tl w.length Cs hC) (allLen_tl w.length Ds hD)]

theorem cross_self : ∀ l : List Nat, crossN l l = sqN l
  | [] => rfl
  | a :: l => by show a * a + crossN l l = a * a + sqN l; rw [cross_self l]

theorem sq_prof (w : List Bool) (Cs : List (List Bool)) (h : AllLen w.length Cs) : sqN (prof Cs w) = dbl w Cs Cs :=
  (cross_self (prof Cs w)).symm.trans (cross_prof w Cs Cs h h)

theorem len_prof : ∀ (w : List Bool) (Cs : List (List Bool)), (prof Cs w).length = w.length
  | [], _ => rfl
  | _ :: w, Cs => congrArg Nat.succ (len_prof w (mapT Cs))

/-- **Triple agreement identity for binary words.** -/
theorem agr3_id : ∀ (a b w : List Bool), a.length = w.length → b.length = w.length →
    2 * agr3 a b w + w.length = agr a w + agr b w + agr a b
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, ha, _ => Nat.noConfusion ha
  | [], _ :: _, [], _, hb => Nat.noConfusion hb
  | [], _ :: _, _ :: _, ha, _ => Nat.noConfusion ha
  | _ :: _, [], [], ha, _ => Nat.noConfusion ha
  | _ :: _, [], _ :: _, _, hb => Nat.noConfusion hb
  | _ :: _, _ :: _, [], ha, _ => Nat.noConfusion ha
  | x :: a, y :: b, z :: w, ha, hb => by
    have ih := agr3_id a b w (Nat.succ.inj ha) (Nat.succ.inj hb)
    show 2 * (eqb x z * eqb y z + agr3 a b w) + (w.length + 1)
      = (eqb x z + agr a w) + (eqb y z + agr b w) + (eqb x y + agr a b)
    have loc : 2 * (eqb x z * eqb y z) + 1 = eqb x z + eqb y z + eqb x y := by
      cases x <;> cases y <;> cases z <;> rfl
    generalize eqb x z * eqb y z = m at loc ⊢
    generalize eqb x z = u at loc ⊢; generalize eqb y z = v at loc ⊢; generalize eqb x y = t at loc ⊢
    have e : 2 * (m + agr3 a b w) + (w.length + 1) = (2 * m + 1) + (2 * agr3 a b w + w.length) := by
      generalize agr3 a b w = q; generalize w.length = n; lib_nat
    rw [e, loc, ih]
    generalize agr a w = p; generalize agr b w = q; generalize agr a b = r; lib_nat

theorem amgm (a b : Nat) : a * b + a * b ≤ a * a + b * b := by
  match Nat.decLe a b with
  | isTrue h =>
    match Nat.le.dest h with
    | ⟨k, hk⟩ =>
      rw [← hk]
      have e : a * (a + k) + a * (a + k) + k * k = a * a + (a + k) * (a + k) := by lib_nat
      exact e ▸ Nat.le_add_right _ _
  | isFalse h =>
    match Nat.le.dest (Nat.le_of_lt (Nat.gt_of_not_le h)) with
    | ⟨k, hk⟩ =>
      rw [← hk]
      have e : (b + k) * b + (b + k) * b + k * k = (b + k) * (b + k) + b * b := by lib_nat
      exact e ▸ Nat.le_add_right _ _

theorem two_aS (a : Nat) : ∀ l : List Nat, 2 * (a * sumN l) ≤ l.length * (a * a) + sqN l
  | [] => by
    show 2 * (a * 0) ≤ 0 * (a * a) + 0
    have e : 2 * (a * 0) = 0 * (a * a) + 0 := by lib_nat
    exact e ▸ Nat.le_refl _
  | b :: l => by
    have ih := two_aS a l
    have h2 := amgm a b
    show 2 * (a * (b + sumN l)) ≤ (l.length + 1) * (a * a) + (b * b + sqN l)
    have e1 : 2 * (a * (b + sumN l)) = (a * b + a * b) + 2 * (a * sumN l) := by
      generalize sumN l = s; lib_nat
    have e2 : (l.length + 1) * (a * a) + (b * b + sqN l) = (a * a + b * b) + (l.length * (a * a) + sqN l) := by
      generalize l.length = n; generalize sqN l = q; lib_nat
    rw [e1, e2]
    exact Nat.add_le_add h2 ih

/-- **Cauchy–Schwarz in counting form.** -/
theorem cs_nat : ∀ l : List Nat, sumN l * sumN l ≤ l.length * sqN l
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := cs_nat l
    have h2 := two_aS a l
    show (a + sumN l) * (a + sumN l) ≤ (l.length + 1) * (a * a + sqN l)
    have e1 : (a + sumN l) * (a + sumN l) = a * a + 2 * (a * sumN l) + sumN l * sumN l := by
      generalize sumN l = s; lib_nat
    have e2 : (l.length + 1) * (a * a + sqN l) = a * a + (l.length * (a * a) + sqN l) + l.length * sqN l := by
      generalize l.length = n; generalize sqN l = q; lib_nat
    rw [e1, e2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) h2) ih

end LibAccJohnson1

#print axioms LibAccJohnson1.agr_cons
#print axioms LibAccJohnson1.sumAgr_step
#print axioms LibAccJohnson1.allLen_tl
#print axioms LibAccJohnson1.sumAgr_nil
#print axioms LibAccJohnson1.sum_prof
#print axioms LibAccJohnson1.rowS_step
#print axioms LibAccJohnson1.dbl_step
#print axioms LibAccJohnson1.dbl_nil
#print axioms LibAccJohnson1.cross_prof
#print axioms LibAccJohnson1.cross_self
#print axioms LibAccJohnson1.sq_prof
#print axioms LibAccJohnson1.len_prof
#print axioms LibAccJohnson1.agr3_id
#print axioms LibAccJohnson1.amgm
#print axioms LibAccJohnson1.two_aS
#print axioms LibAccJohnson1.cs_nat
