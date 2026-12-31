/-
  T118, the approximate intermediate value theorem. found/BishopIVT — for
  Bishop's reals (found/Bishop2), in grid form: comparisons of a real with
  a rational c/(q+1) (with arbitrarily small slack), a step lemma, totality
  of the comparison in the classical point (from regularity), and the
  theorem: if f(0) ≤ 0 ≤ f(1) and f is uniformly continuous on grids (for
  every k a grid on which consecutive values differ by at most 1/(k+1)),
  then for every k some grid point has |f| ≤ 1/(k+1).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Bishop2
import found.ClassicalPoint

namespace Found

namespace BIVT

open Bishop Bishop2 CP

/-- integers are totally ordered -/
theorem int_total (u v : Int) : LE' u v ∨ LE' v u := by
  have h : v = u + (v - u) := by lib_int
  generalize v - u = d at h
  cases d with
  | ofNat t => exact Or.inl ⟨t, h⟩
  | negSucc t => exact Or.inr ⟨t + 1, by rw [h]; show u = u + -Int.ofNat (t + 1) + Int.ofNat (t + 1); lib_int⟩

/-- x ≤ c/(q+1), with slack 1/(j+1) eventually -/
def LeC (x : R) (c : Int) (q : Nat) : Prop :=
  ∀ j, ∃ M, ∀ n, M ≤ n → LE' (x.a n * N q * N j) ((c * N j + N q) * D x.b n)

/-- x ≥ c/(q+1) -/
def GeC (x : R) (c : Int) (q : Nat) : Prop :=
  ∀ j, ∃ M, ∀ n, M ≤ n → LE' ((c * N j - N q) * D x.b n) (x.a n * N q * N j)

/-- |x − y| ≤ 1/(q+1) -/
def DifLe (x y : R) (q : Nat) : Prop :=
  ∀ j, ∃ M, ∀ n, M ≤ n → Bnd ((x.a n * D y.b n - y.a n * D x.b n) * N q * N j) ((N j + N q) * D x.b n * D y.b n)

theorem le_mulI {u v : Int} (h : LE' u v) (w : Int) (k : Nat) (hw : w = Int.ofNat k) : LE' (u * w) (v * w) := by
  rw [hw]; exact le_mulN k h

/-- step: if y ≤ c/Q and |x − y| ≤ 1/Q then x ≤ (c+1)/Q -/
theorem step_le {x y : R} {c : Int} {q : Nat} (hy : LeC y c q) (hd : DifLe x y q) : LeC x (c + 1) q := fun j =>
  match hy (2 * j + 1), hd (2 * j + 1) with
  | ⟨M1, h1⟩, ⟨M2, h2⟩ => ⟨M1 + M2, fun n hn => by
      have a1 := le_mulN (x.b n + 1) (h1 n (Nat.le_trans (Nat.le_add_right M1 M2) hn))
      have a2 := (h2 n (Nat.le_trans (Nat.le_add_left M2 M1) hn)).2
      have s := le_add' a1 a2
      apply le_cancel (2 * y.b n + 1)
      refine le_eq ?_ (le_eq' s ?_)
      · show x.a n * N q * N j * Int.ofNat (2 * y.b n + 1 + 1) =
          y.a n * N q * N (2 * j + 1) * Int.ofNat (x.b n + 1) + (x.a n * D y.b n - y.a n * D x.b n) * N q * N (2 * j + 1)
        show x.a n * N q * N j * (2 * D y.b n) =
          y.a n * N q * (2 * N j) * D x.b n + (x.a n * D y.b n - y.a n * D x.b n) * N q * (2 * N j)
        lib_int
      · show (c * N (2 * j + 1) + N q) * D y.b n * Int.ofNat (x.b n + 1) + (N (2 * j + 1) + N q) * D x.b n * D y.b n =
          ((c + 1) * N j + N q) * D x.b n * Int.ofNat (2 * y.b n + 1 + 1)
        show (c * (2 * N j) + N q) * D y.b n * D x.b n + (2 * N j + N q) * D x.b n * D y.b n =
          ((c + 1) * N j + N q) * D x.b n * (2 * D y.b n)
        lib_int⟩

theorem le_mono {x : R} {c c' : Int} {q : Nat} (h : LeC x c q) (hc : LE' c c') : LeC x c' q := fun j =>
  match h j with
  | ⟨M, hM⟩ => ⟨M, fun n hn => le_trans' (hM n hn)
      (le_mulN (x.b n + 1) (le_add' (le_mulN (j + 1) hc) (le_refl' (N q))))⟩

theorem ge_mono {x : R} {c c' : Int} {q : Nat} (h : GeC x c q) (hc : LE' c' c) : GeC x c' q := fun j =>
  match h j with
  | ⟨M, hM⟩ => ⟨M, fun n hn => le_trans'
      (le_mulN (x.b n + 1) (le_add' (le_mulN (j + 1) hc) (le_refl' (-N q)))) (hM n hn)⟩

/-- least index with a property (classical point) -/
theorem least_nat (K : Classical') (P : Nat → Prop) : (m : Nat) → ∀ i, i ≤ m → P i →
    ∃ i0, i0 ≤ i ∧ P i0 ∧ ∀ i', i' < i0 → ¬ P i'
  | 0, i, hi, hp => ⟨i, Nat.le_refl i, hp, fun _ h' => absurd (Nat.lt_of_lt_of_le h' hi) (Nat.not_lt_zero _)⟩
  | m + 1, i, hi, hp => (K.lem (∃ i', i' < i ∧ P i')).elim
      (fun ⟨i', h', hp'⟩ => match least_nat K P m i' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h' hi)) hp' with
        | ⟨i0, h0, p0, l0⟩ => ⟨i0, Nat.le_trans h0 (Nat.le_of_lt h'), p0, l0⟩)
      (fun hn => ⟨i, Nat.le_refl i, hp, fun _ h' p' => hn ⟨_, h', p'⟩⟩)

theorem le_nat {a b : Nat} (h : a ≤ b) : LE' (Int.ofNat a) (Int.ofNat b) :=
  match Nat.le.dest h with
  | ⟨k, e⟩ => ⟨k, by rw [← e]; rfl⟩

theorem le_cancel' {u v : Int} (P : Nat) (hP : 0 < P) (h : LE' (u * Int.ofNat P) (v * Int.ofNat P)) : LE' u v :=
  match P, hP, h with
  | k + 1, _, h => le_cancel k h

theorem pos_prod (a b c d : Nat) : 0 < (a + 1) * (b + 1) * (c + 1) * (d + 1) :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)) (Nat.succ_pos c)) (Nat.succ_pos d)

/-- totality in the classical point: if not x ≥ c/Q then x ≤ c/Q -/
theorem total_le (K : Classical') {x : R} {c : Int} {q : Nat} (h : ¬ GeC x c q) : LeC x c q := by
  have h1 : ∃ j0, ¬ ∃ M, ∀ n, M ≤ n → LE' ((c * N j0 - N q) * D x.b n) (x.a n * N q * N j0) :=
    dne K _ (fun hn => h (fun j => dne K _ (fun hj => hn ⟨j, hj⟩)))
  match h1 with
  | ⟨j0, hj0⟩ =>
    have bad : ∀ M, ∃ n, M ≤ n ∧ LE' (x.a n * N q * N j0) ((c * N j0 - N q) * D x.b n) := fun M =>
      dne K _ (fun hn => hj0 ⟨M, fun n hn' => (int_total _ _).elim id (fun hle => (hn ⟨n, hn', hle⟩).elim)⟩)
    intro j
    refine ⟨2 * x.C * (j0 + 1), fun m hm => ?_⟩
    match bad (2 * x.C * (j0 + 1)) with
    | ⟨n, hn, hb⟩ =>
      have reg := (x.reg m n).2
      have E1 := le_mulN ((x.b m + 1) * (m + 1) * (n + 1)) hb
      have E2 := le_mulN ((q + 1) * (j0 + 1)) reg
      have S := le_add' E1 E2
      -- key: C J0 (Nm + Nn) ≤ Nm Nn
      have Am := le_nat (Nat.le_trans hm (Nat.le_succ m))
      have An := le_nat (Nat.le_trans hn (Nat.le_succ n))
      have k2 := le_add' (le_mulN (m + 1) An) (le_mulN (n + 1) Am)
      have key : LE' (Int.ofNat x.C * N j0 * (N m + N n)) (N m * N n) := le_cancel 1 (le_eq (by
          show Int.ofNat x.C * N j0 * (N m + N n) * (1 + 1) =
            Int.ofNat (2 * x.C * (j0 + 1)) * Int.ofNat (m + 1) + Int.ofNat (2 * x.C * (j0 + 1)) * Int.ofNat (n + 1)
          show Int.ofNat x.C * N j0 * (N m + N n) * 2 = 2 * Int.ofNat x.C * N j0 * N m + 2 * Int.ofNat x.C * N j0 * N n
          lib_int) (le_eq' k2 (by
          show Int.ofNat (n + 1) * Int.ofNat (m + 1) + Int.ofNat (m + 1) * Int.ofNat (n + 1) = N m * N n * (1 + 1)
          show N n * N m + N m * N n = N m * N n * 2
          lib_int)))
      have key2 := le_mulN ((q + 1) * (x.b m + 1) * (x.b n + 1)) key
      have T := le_trans' S (le_eq (by
          show (c * N j0 - N q) * D x.b n * (D x.b m * N m * N n) + Int.ofNat x.C * (N m + N n) * D x.b m * D x.b n * (N q * N j0) =
            (c * N j0 - N q) * D x.b n * (D x.b m * N m * N n) + Int.ofNat x.C * N j0 * (N m + N n) * (N q * D x.b m * D x.b n)
          lib_int) (le_add' (le_refl' _) key2))
      have T2 : LE' (x.a m * N q * Int.ofNat ((x.b n + 1) * (m + 1) * (n + 1) * (j0 + 1)))
          (c * D x.b m * Int.ofNat ((x.b n + 1) * (m + 1) * (n + 1) * (j0 + 1))) := le_eq (by
          show x.a m * N q * (D x.b n * N m * N n * N j0) =
            x.a n * N q * N j0 * (D x.b m * N m * N n) + (x.a m * D x.b n - x.a n * D x.b m) * N m * N n * (N q * N j0)
          lib_int) (le_eq' T (by
          show (c * N j0 - N q) * D x.b n * (D x.b m * N m * N n) + N m * N n * (N q * D x.b m * D x.b n) =
            c * D x.b m * (D x.b n * N m * N n * N j0)
          lib_int))
      have T3 := le_cancel' _ (pos_prod _ _ _ _) T2
      have T4 := le_mulN (j + 1) T3
      exact le_trans' T4 (le_eq (by show c * D x.b m * N j = c * D x.b m * N j + 0; lib_int)
        (le_eq' (le_add' (le_refl' (c * D x.b m * N j)) (⟨(q + 1) * (x.b m + 1), by
            show N q * D x.b m = 0 + Int.ofNat ((q + 1) * (x.b m + 1)); show N q * D x.b m = 0 + N q * D x.b m; lib_int⟩ :
            LE' 0 (N q * D x.b m))) (by lib_int)))

/-- the approximate intermediate value theorem (grid form): F N i is the value at i/(N+1) -/
theorem approx_ivt (K : Classical') (F : Nat → Nat → R)
    (h0 : ∀ N q, LeC (F N 0) 0 q) (h1 : ∀ N q, GeC (F N (N + 1)) 0 q)
    (hc : ∀ k, ∃ N, ∀ i, i ≤ N → DifLe (F N (i + 1)) (F N i) k) (k : Nat) :
    ∃ N i, i ≤ N + 1 ∧ LeC (F N i) 2 (4 * k + 3) ∧ GeC (F N i) (-2) (4 * k + 3) :=
  match hc (4 * k + 3) with
  | ⟨N, hN⟩ =>
    have hP : GeC (F N (N + 1)) (-2) (4 * k + 3) := ge_mono (h1 N _) ⟨2, rfl⟩
    match least_nat K (fun i => GeC (F N i) (-2) (4 * k + 3)) (N + 1) (N + 1) (Nat.le_refl _) hP with
    | ⟨0, _, p0, _⟩ => ⟨N, 0, Nat.zero_le _, le_mono (h0 N _) ⟨2, rfl⟩, p0⟩
    | ⟨i + 1, hi, p0, lmin⟩ =>
      have hle : LeC (F N i) (-2) (4 * k + 3) := total_le K (lmin i (Nat.lt_succ_self i))
      have hst := step_le hle (hN i (Nat.le_of_succ_le_succ hi))
      ⟨N, i + 1, hi, le_mono hst ⟨3, rfl⟩, p0⟩

end BIVT

end Found

#print axioms Found.BIVT.int_total
#print axioms Found.BIVT.step_le
#print axioms Found.BIVT.le_mono
#print axioms Found.BIVT.ge_mono
#print axioms Found.BIVT.least_nat
#print axioms Found.BIVT.total_le
#print axioms Found.BIVT.approx_ivt
#print axioms Found.BIVT.le_mulI
#print axioms Found.BIVT.le_nat
#print axioms Found.BIVT.le_cancel'
#print axioms Found.BIVT.pos_prod
