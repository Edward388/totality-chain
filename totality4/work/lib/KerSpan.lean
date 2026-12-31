/-
  lib/KerSpan.lean — T46 shared library (a span certificate makes the kernel of A that of the chosen rows):
    sumN f n               Σ_{k<n} f k (recursive, Int)
    dot r x n              Σ_{k<n} r[k]·x_k
    sum_lin                Σ_k lin m (column k of bs)·x_k = lin m (dot b x)_b
    ker_eq                 spanB A ri ds Ms n = true, the rows ri kill x  ⇒  every row of A kills x
  So with LibMinorCert (rows ri independent) and LibRankSpan (all rows in their span) the solution space of A x = 0
  is cut out by |ri| independent equations (agent1 T21: dim ker = #cols − rank).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RankSpan

namespace LibKerSpan
open LibSmithCheck LibMinorCert LibRankSpan

def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

def dot (r : List Int) (x : Nat → Int) (n : Nat) : Int := sumN (fun k => nthI r k * x k) n

theorem sumN_congr (f g : Nat → Int) : ∀ n, (∀ k, k < n → f k = g k) → sumN f n = sumN g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumN f n + f n = sumN g n + g n
    rw [sumN_congr f g n (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem sumN_lin (a : Int) (f g : Nat → Int) : ∀ n, sumN (fun k => a * f k + g k) n = a * sumN f n + sumN g n
  | 0 => by show (0 : Int) = a * 0 + 0; lib_int
  | n + 1 => by
    show sumN (fun k => a * f k + g k) n + (a * f n + g n) = a * (sumN f n + f n) + (sumN g n + g n)
    rw [sumN_lin a f g n]
    generalize sumN f n = u; generalize sumN g n = v; generalize f n = p; generalize g n = q
    lib_int

theorem sumN_zero : ∀ n, sumN (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by
    show sumN (fun _ => (0 : Int)) n + 0 = 0
    rw [sumN_zero n]; rfl

def dots (bs : List (List Int)) (x : Nat → Int) (n : Nat) : List Int := bs.map (fun b => dot b x n)

/-- **Σ_k lin m (column k)·x_k = lin m (row dots).** -/
theorem sum_lin (x : Nat → Int) (n : Nat) : ∀ (m : List Int) (bs : List (List Int)),
    sumN (fun k => lin m (colK bs k) * x k) n = lin m (dots bs x n)
  | [], [] => (sumN_congr _ _ n (fun k _ => by show (0 : Int) * x k = 0; lib_int)).trans (sumN_zero n)
  | [], _ :: _ => (sumN_congr _ _ n (fun k _ => by show (0 : Int) * x k = 0; lib_int)).trans (sumN_zero n)
  | _ :: _, [] => (sumN_congr _ _ n (fun k _ => by show (0 : Int) * x k = 0; lib_int)).trans (sumN_zero n)
  | a :: ms, b :: bs => by
    show sumN (fun k => (a * nthI b k + lin ms (colK bs k)) * x k) n = a * dot b x n + lin ms (dots bs x n)
    rw [← sum_lin x n ms bs]
    have e : ∀ k, (a * nthI b k + lin ms (colK bs k)) * x k = a * (nthI b k * x k) + lin ms (colK bs k) * x k := by
      intro k; generalize nthI b k = p; generalize lin ms (colK bs k) = q; generalize x k = r; lib_int
    rw [sumN_congr _ _ n (fun k _ => e k)]
    exact sumN_lin a _ _ n

theorem lin_zero : ∀ (m vs : List Int), (∀ j, j < vs.length → nthI vs j = 0) → lin m vs = 0
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: ms, v :: vs, h => by
    show a * v + lin ms vs = 0
    have h0 : v = 0 := h 0 (Nat.succ_pos _)
    rw [h0, lin_zero ms vs (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]
    show a * 0 + 0 = 0; lib_int

theorem dots_sel (A : List (List Int)) (x : Nat → Int) (n : Nat) : ∀ (ri : List Nat) (j : Nat), j < ri.length →
    nthI (dots (selRows A ri) x n) j = dot (nthR A (nthN ri j)) x n
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, 0, _ => rfl
  | _ :: rs, j + 1, h => dots_sel A x n rs j (Nat.lt_of_succ_lt_succ h)

theorem dots_len (x : Nat → Int) (n : Nat) : ∀ bs : List (List Int), (dots bs x n).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (dots_len x n bs)

theorem sel_len (A : List (List Int)) : ∀ ri : List Nat, (selRows A ri).length = ri.length
  | [] => rfl
  | _ :: rs => congrArg Nat.succ (sel_len A rs)

/-- **Kernel: if the rows ri kill x, every row of A kills x.** -/
theorem ker_eq (A : List (List Int)) (ri : List Nat) (ds : List Int) (Ms : List (List Int)) (n : Nat)
    (h : spanB A ri ds Ms n = true) (x : Nat → Int)
    (hx : ∀ j, j < ri.length → dot (nthR A (nthN ri j)) x n = 0) :
    ∀ i, i < A.length → dot (nthR A i) x n = 0 := by
  intro i hi
  obtain ⟨hd, hk⟩ := span_sound A ri ds Ms n h i hi
  have e : nthI ds i * dot (nthR A i) x n = 0 := by
    have e1 : nthI ds i * dot (nthR A i) x n = sumN (fun k => (nthI ds i * matL A i k) * x k) n := by
      show nthI ds i * sumN (fun k => nthI (nthR A i) k * x k) n = _
      have := sumN_lin (nthI ds i) (fun k => nthI (nthR A i) k * x k) (fun _ => 0) n
      rw [sumN_zero] at this
      have e2 : ∀ k, (nthI ds i * matL A i k) * x k = nthI ds i * (nthI (nthR A i) k * x k) + 0 := by
        intro k; show (nthI ds i * nthI (nthR A i) k) * x k = _
        generalize nthI ds i = p; generalize nthI (nthR A i) k = q; generalize x k = r; lib_int
      rw [sumN_congr _ _ n (fun k _ => e2 k), this]
      show _ = _ + 0; lib_int
    rw [e1, sumN_congr _ _ n (fun k hk' => by rw [hk k hk']), sum_lin x n]
    apply lin_zero
    intro j hj
    rw [dots_len, sel_len] at hj
    rw [dots_sel A x n ri j hj]
    exact hx j hj
  cases LibInt.int_noZD (nthI ds i) (dot (nthR A i) x n) e with
  | inl e' => exact (hd e').elim
  | inr e' => exact e'

end LibKerSpan

#print axioms LibKerSpan.sumN_congr
#print axioms LibKerSpan.sumN_lin
#print axioms LibKerSpan.sum_lin
#print axioms LibKerSpan.lin_zero
#print axioms LibKerSpan.dots_sel
#print axioms LibKerSpan.ker_eq

#print axioms LibKerSpan.sumN_zero
#print axioms LibKerSpan.dots_len
#print axioms LibKerSpan.sel_len
