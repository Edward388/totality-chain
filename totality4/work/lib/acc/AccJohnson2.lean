/-
  lib/acc/AccJohnson2.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification step (J3), part 2: the
  Johnson bound for binary codes in integer form. If L ≥ 1 words Cs of length N each agree with w in at least a places
  (2a ≥ N), and any two different entries of Cs agree in at most b places, then
      L·2a² + L·N² + N·b ≤ N² + L·N·b + L·2N·a,
  i.e. L·(2(a − N/2)² − N(b − N/2)) ≤ N(N − b)/2 (johnson). Proof: Σ agreements A satisfies A² ≤ N·Σ_{c,c'} agr3
  (Cauchy–Schwarz on the profile), the triple agreement identity turns the double sum into 2L·A plus the pairwise
  agreements, and the pairwise agreements are at most L·N + L(L−1)·b.
    pRow, pS, colAgr, AllGe, PairLe, row_id, dbl_id, agr_self, pS_le, sum_ge, mono_sq, cancel_mul, cancel_add, johnson
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJohnson1

namespace LibAccJohnson2
open LibAccJohnson1

def pRow (c : List Bool) : List (List Bool) → Nat
  | [] => 0
  | d :: Ds => agr c d + pRow c Ds

def pS (Ds : List (List Bool)) : List (List Bool) → Nat
  | [] => 0
  | c :: Cs => pRow c Ds + pS Ds Cs

def colAgr (d : List Bool) : List (List Bool) → Nat
  | [] => 0
  | c :: Cs => agr c d + colAgr d Cs

def AllGe (a : Nat) (w : List Bool) : List (List Bool) → Prop
  | [] => True
  | c :: Cs => a ≤ agr c w ∧ AllGe a w Cs

def AllPair (b : Nat) (c : List Bool) : List (List Bool) → Prop
  | [] => True
  | d :: Ds => (agr c d ≤ b ∧ agr d c ≤ b) ∧ AllPair b c Ds

def PairLe (b : Nat) : List (List Bool) → Prop
  | [] => True
  | c :: Cs => AllPair b c Cs ∧ PairLe b Cs

theorem row_id (w c : List Bool) (hc : c.length = w.length) : ∀ Ds : List (List Bool), AllLen w.length Ds →
    2 * rowS w c Ds + Ds.length * w.length = Ds.length * agr c w + sumAgr w Ds + pRow c Ds
  | [], _ => by
    show 2 * 0 + 0 * w.length = 0 * agr c w + 0 + 0
    generalize w.length = n; generalize agr c w = x; lib_nat
  | d :: Ds, ⟨hd, hs⟩ => by
    have ih := row_id w c hc Ds hs
    have h1 := agr3_id c d w hc hd
    show 2 * (agr3 c d w + rowS w c Ds) + (Ds.length + 1) * w.length
      = (Ds.length + 1) * agr c w + (agr d w + sumAgr w Ds) + (agr c d + pRow c Ds)
    generalize agr3 c d w = t at h1 ⊢; generalize rowS w c Ds = R at ih ⊢; generalize Ds.length = l at ih ⊢
    generalize w.length = n at h1 ih ⊢
    have e : 2 * (t + R) + (l + 1) * n = (2 * t + n) + (2 * R + l * n) := by lib_nat
    rw [e, h1, ih]
    generalize agr c w = x; generalize agr d w = y; generalize agr c d = z; generalize sumAgr w Ds = s
    generalize pRow c Ds = q; lib_nat

theorem dbl_id (w : List Bool) (Ds : List (List Bool)) (hD : AllLen w.length Ds) : ∀ Cs : List (List Bool),
    AllLen w.length Cs →
    2 * dbl w Ds Cs + Cs.length * (Ds.length * w.length) = Ds.length * sumAgr w Cs + Cs.length * sumAgr w Ds + pS Ds Cs
  | [], _ => by
    show 2 * 0 + 0 * (Ds.length * w.length) = Ds.length * 0 + 0 * sumAgr w Ds + 0
    generalize Ds.length * w.length = n; generalize Ds.length = l; generalize sumAgr w Ds = s; lib_nat
  | c :: Cs, ⟨hc, hs⟩ => by
    have ih := dbl_id w Ds hD Cs hs
    have h1 := row_id w c hc Ds hD
    show 2 * (rowS w c Ds + dbl w Ds Cs) + (Cs.length + 1) * (Ds.length * w.length)
      = Ds.length * (agr c w + sumAgr w Cs) + (Cs.length + 1) * sumAgr w Ds + (pRow c Ds + pS Ds Cs)
    generalize rowS w c Ds = R at h1 ⊢; generalize dbl w Ds Cs = Q at ih ⊢
    generalize Ds.length = l at h1 ih ⊢; generalize w.length = n at h1 ih ⊢; generalize Cs.length = m at ih ⊢
    have e : 2 * (R + Q) + (m + 1) * (l * n) = (2 * R + l * n) + (2 * Q + m * (l * n)) := by lib_nat
    rw [e, h1, ih]
    generalize agr c w = x; generalize sumAgr w Cs = s; generalize sumAgr w Ds = s'
    generalize pRow c Ds = q; generalize pS Ds Cs = q'; lib_nat

theorem agr_self : ∀ c : List Bool, agr c c = c.length
  | [] => rfl
  | x :: c => by
    show eqb x x + agr c c = c.length + 1
    rw [agr_self c]
    have h : eqb x x = 1 := by cases x <;> rfl
    rw [h]; exact Nat.add_comm 1 c.length

theorem pS_cons_col (d : List Bool) (Ds : List (List Bool)) : ∀ Cs : List (List Bool),
    pS (d :: Ds) Cs = colAgr d Cs + pS Ds Cs
  | [] => rfl
  | c :: Cs => by
    show (agr c d + pRow c Ds) + pS (d :: Ds) Cs = (agr c d + colAgr d Cs) + (pRow c Ds + pS Ds Cs)
    rw [pS_cons_col d Ds Cs]
    generalize agr c d = u; generalize pRow c Ds = v; generalize colAgr d Cs = s; generalize pS Ds Cs = t; lib_nat

theorem pair_bounds (b : Nat) (c : List Bool) : ∀ Cs : List (List Bool), AllPair b c Cs →
    pRow c Cs ≤ Cs.length * b ∧ colAgr c Cs ≤ Cs.length * b
  | [], _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | d :: Ds, ⟨⟨h1, h2⟩, hs⟩ => by
    have ih := pair_bounds b c Ds hs
    have e : (Ds.length + 1) * b = b + Ds.length * b := by generalize Ds.length = l; lib_nat
    show agr c d + pRow c Ds ≤ (Ds.length + 1) * b ∧ agr d c + colAgr c Ds ≤ (Ds.length + 1) * b
    rw [e]
    exact ⟨Nat.add_le_add h1 ih.1, Nat.add_le_add h2 ih.2⟩

theorem pS_le (b N : Nat) : ∀ Cs : List (List Bool), AllLen N Cs → PairLe b Cs →
    pS Cs Cs + Cs.length * b ≤ Cs.length * N + Cs.length * (Cs.length * b)
  | [], _, _ => Nat.le_of_eq (by show 0 + 0 * b = 0 * N + 0 * (0 * b); lib_nat)
  | c :: Cs, ⟨hc, hs⟩, ⟨hp, hps⟩ => by
    have ih := pS_le b N Cs hs hps
    have hb := pair_bounds b c Cs hp
    have e0 : pS (c :: Cs) (c :: Cs) = (agr c c + pRow c Cs) + (colAgr c Cs + pS Cs Cs) := by
      show (agr c c + pRow c Cs) + pS (c :: Cs) Cs = _
      rw [pS_cons_col]
    rw [e0, agr_self c, hc]
    show (N + pRow c Cs) + (colAgr c Cs + pS Cs Cs) + (Cs.length + 1) * b
      ≤ (Cs.length + 1) * N + (Cs.length + 1) * ((Cs.length + 1) * b)
    have s1 : (N + pRow c Cs) + (colAgr c Cs + pS Cs Cs) + (Cs.length + 1) * b
        ≤ (N + Cs.length * b) + (Cs.length * b + pS Cs Cs) + (Cs.length + 1) * b :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hb.1 N) (Nat.add_le_add_right hb.2 _)) _
    refine Nat.le_trans s1 ?_
    generalize pS Cs Cs = P at ih ⊢; generalize Cs.length = l at ih ⊢
    have e1 : (N + l * b) + (l * b + P) + (l + 1) * b = (N + l * b + l * b + b) + (P + l * b) := by lib_nat
    have e2 : (l + 1) * N + (l + 1) * ((l + 1) * b) = (N + l * b + l * b + b) + (l * N + l * (l * b)) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add_left ih _

theorem sum_ge (a : Nat) (w : List Bool) : ∀ Cs : List (List Bool), AllGe a w Cs → Cs.length * a ≤ sumAgr w Cs
  | [], _ => Nat.le_of_eq (Nat.zero_mul a)
  | c :: Cs, ⟨h1, hs⟩ => by
    have ih := sum_ge a w Cs hs
    have e : (Cs.length + 1) * a = a + Cs.length * a := by generalize Cs.length = l; lib_nat
    show (Cs.length + 1) * a ≤ agr c w + sumAgr w Cs
    rw [e]; exact Nat.add_le_add h1 ih

theorem cancel_add (x y c : Nat) (h : x + c ≤ y + c) : x ≤ y := by
  match Nat.decLe x y with
  | isTrue hh => exact hh
  | isFalse hh =>
    have h1 : y + 1 ≤ x := Nat.gt_of_not_le hh
    have h2 : y + c + 1 ≤ y + c := by
      have e : y + c + 1 = (y + 1) + c := by lib_nat
      rw [e]; exact Nat.le_trans (Nat.add_le_add_right h1 c) h
    exact absurd h2 (Nat.not_succ_le_self _)

theorem cancel_mul (L x y : Nat) (hL : 1 ≤ L) (h : L * x ≤ L * y) : x ≤ y := by
  match Nat.decLe x y with
  | isTrue hh => exact hh
  | isFalse hh =>
    have h1 : y + 1 ≤ x := Nat.gt_of_not_le hh
    have h2 : L * (y + 1) ≤ L * y := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl L) h1) h
    have e : L * (y + 1) = L * y + L := by lib_nat
    rw [e] at h2
    have h3 : L * y + 1 ≤ L * y := Nat.le_trans (Nat.add_le_add_left hL _) h2
    exact absurd h3 (Nat.not_succ_le_self _)

/-- Monotonicity of 2A² − 2NLA above A = La when 2a ≥ N. -/
theorem mono_sq (L N a A : Nat) (ha : N ≤ 2 * a) (hA : L * a ≤ A) :
    2 * ((L * a) * (L * a)) + 2 * (N * L * A) ≤ 2 * (A * A) + 2 * (N * L * (L * a)) := by
  match Nat.le.dest hA with
  | ⟨e, he⟩ =>
    rw [← he]
    have key : 2 * (N * L * e) ≤ 4 * (L * a * e) + 2 * (e * e) := by
      have h1 : N * L * e ≤ (2 * a) * L * e := Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.le_refl L)) (Nat.le_refl e)
      have e1 : 4 * (L * a * e) = 2 * ((2 * a) * L * e) := by lib_nat
      rw [e1]
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) h1) (Nat.le_add_right _ _)
    generalize L * a = M at key ⊢
    have e2 : 2 * (M * M) + 2 * (N * L * (M + e)) = (2 * (M * M) + 2 * (N * L * M)) + 2 * (N * L * e) := by lib_nat
    have e3 : 2 * ((M + e) * (M + e)) + 2 * (N * L * M) = (2 * (M * M) + 2 * (N * L * M)) + (4 * (M * e) + 2 * (e * e)) := by lib_nat
    rw [e2, e3]
    exact Nat.add_le_add_left key _

/-- **Johnson bound (binary, integer form).** -/
theorem johnson (w : List Bool) (Cs : List (List Bool)) (a b : Nat) (hL : AllLen w.length Cs) (hP : PairLe b Cs)
    (hG : AllGe a w Cs) (ha : w.length ≤ 2 * a) (hne : 1 ≤ Cs.length) :
    Cs.length * (2 * (a * a)) + Cs.length * (w.length * w.length) + w.length * b
      ≤ w.length * w.length + Cs.length * (w.length * b) + Cs.length * (2 * w.length * a) := by
  have hcs := cs_nat (prof Cs w)
  rw [len_prof, sum_prof w Cs hL, sq_prof w Cs hL] at hcs
  have hid := dbl_id w Cs hL Cs hL
  have hp := pS_le b w.length Cs hL hP
  have hm := mono_sq Cs.length w.length a (sumAgr w Cs) ha (sum_ge a w Cs hG)
  generalize sumAgr w Cs = A at hcs hid hm
  generalize dbl w Cs Cs = D at hcs hid
  generalize pS Cs Cs = P at hid hp
  generalize Cs.length = L at hid hp hm hne ⊢
  generalize w.length = N at hcs hid hp hm ha ⊢
  have s1 : 2 * (A * A) + L * L * N * N + N * L * b ≤ 2 * (N * D) + L * L * N * N + N * L * b :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) hcs) _) _
  have e1 : 2 * (N * D) + L * L * N * N + N * L * b = N * (2 * D + L * (L * N)) + N * L * b := by lib_nat
  rw [e1, hid] at s1
  have e2 : N * (L * A + L * A + P) + N * L * b = 2 * (N * L * A) + N * (P + L * b) := by lib_nat
  rw [e2] at s1
  have s2 : 2 * (A * A) + L * L * N * N + N * L * b ≤ 2 * (N * L * A) + N * (L * N + L * (L * b)) :=
    Nat.le_trans s1 (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl N) hp) _)
  have s3 : (2 * ((L * a) * (L * a)) + L * L * N * N + N * L * b) + 2 * (N * L * A)
      ≤ (2 * (N * L * A) + N * (L * N + L * (L * b))) + 2 * (N * L * (L * a)) := by
    have t1 : (2 * ((L * a) * (L * a)) + L * L * N * N + N * L * b) + 2 * (N * L * A)
        = (2 * ((L * a) * (L * a)) + 2 * (N * L * A)) + (L * L * N * N + N * L * b) := by lib_nat
    have t2 : (2 * (A * A) + 2 * (N * L * (L * a))) + (L * L * N * N + N * L * b)
        = (2 * (A * A) + L * L * N * N + N * L * b) + 2 * (N * L * (L * a)) := by lib_nat
    rw [t1]
    exact Nat.le_trans (Nat.add_le_add_right hm _) (t2 ▸ Nat.add_le_add_right s2 _)
  have e3 : (2 * (N * L * A) + N * (L * N + L * (L * b))) + 2 * (N * L * (L * a))
      = (N * (L * N + L * (L * b)) + 2 * (N * L * (L * a))) + 2 * (N * L * A) := by lib_nat
  rw [e3] at s3
  have s4 := cancel_add _ _ _ s3
  have e4 : 2 * ((L * a) * (L * a)) + L * L * N * N + N * L * b = L * (L * (2 * (a * a)) + L * (N * N) + N * b) := by lib_nat
  have e5 : N * (L * N + L * (L * b)) + 2 * (N * L * (L * a)) = L * (N * N + L * (N * b) + L * (2 * N * a)) := by lib_nat
  rw [e4, e5] at s4
  exact cancel_mul L _ _ hne s4

end LibAccJohnson2

#print axioms LibAccJohnson2.row_id
#print axioms LibAccJohnson2.dbl_id
#print axioms LibAccJohnson2.agr_self
#print axioms LibAccJohnson2.pS_cons_col
#print axioms LibAccJohnson2.pair_bounds
#print axioms LibAccJohnson2.pS_le
#print axioms LibAccJohnson2.sum_ge
#print axioms LibAccJohnson2.cancel_add
#print axioms LibAccJohnson2.cancel_mul
#print axioms LibAccJohnson2.mono_sq
#print axioms LibAccJohnson2.johnson
