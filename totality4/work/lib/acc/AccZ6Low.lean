/-
  lib/acc/AccZ6Low.lean — T46 shared library, P vs NP cell 5' (round 1282, linear jzs ladder L4).
  Q k v j u counts subsets S of [j] with sum_S v = u by |S| mod 4; a_j = (c0 - c2) + i (c1 - c3) (A_Q), total 2^j (tot_sum).
  NoGood: no residue has two subsets with sizes differing by 2 mod 4. Then 2 |a_u|^2 >= m_u^2 pointwise, Cauchy-Schwarz
  gives 2 * 6^k |a_N|^2 >= 4^N (low_bound), and with nrm_iter: 16^N <= 2 * 6^k * 15^N (zs_lin).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Iter
namespace LibAccZ6Low
open LibAccZ6Sum (sumV s6 cons Agree Resp sumV_congr sum_shift sub)
open LibAccZ6Sos (NN nn_add nn_cmul nn_sq nn_sumV nn_of_mul sumV_add sumV_sub sumV_cmul cv resp_T)
open LibAccZ6Dp (isZ a0 A nrm)
open LibAccZ6Iter (isZ' isZ_eq sum_ind sumV_zero nrm_iter)

/-- Signed-size counts: Q k v j u = (c0, c1, c2, c3), c_rho = number of S subset of [j] with sum_S v = u and |S| = rho mod 4. -/
def Q (k : Nat) (v : Nat → Nat → Nat) : Nat → (Nat → Nat) → Int × Int × Int × Int
  | 0, u => (a0 k u, 0, 0, 0)
  | j + 1, u => ((Q k v j u).1 + (Q k v j (sub u (cv 1 (v j)))).2.2.2,
      (Q k v j u).2.1 + (Q k v j (sub u (cv 1 (v j)))).1,
      (Q k v j u).2.2.1 + (Q k v j (sub u (cv 1 (v j)))).2.1,
      (Q k v j u).2.2.2 + (Q k v j (sub u (cv 1 (v j)))).2.2.1)

theorem A_Q (k : Nat) (v : Nat → Nat → Nat) : ∀ (j : Nat) (u : Nat → Nat),
    (A k v j u).1 = (Q k v j u).1 - (Q k v j u).2.2.1 ∧ (A k v j u).2 = (Q k v j u).2.1 - (Q k v j u).2.2.2
  | 0, u => ⟨by show a0 k u = a0 k u - 0; lib_int, rfl⟩
  | j + 1, u => by
    have h1 := A_Q k v j u
    have h2 := A_Q k v j (sub u (cv 1 (v j)))
    refine ⟨?_, ?_⟩
    · show (A k v j u).1 - (A k v j (sub u (cv 1 (v j)))).2 = _
      rw [h1.1, h2.2]
      show _ = (Q k v j u).1 + (Q k v j (sub u (cv 1 (v j)))).2.2.2 - ((Q k v j u).2.2.1 + (Q k v j (sub u (cv 1 (v j)))).2.1)
      lib_int
    · show (A k v j u).2 + (A k v j (sub u (cv 1 (v j)))).1 = _
      rw [h1.2, h2.1]
      show _ = (Q k v j u).2.1 + (Q k v j (sub u (cv 1 (v j)))).1 - ((Q k v j u).2.2.2 + (Q k v j (sub u (cv 1 (v j)))).2.2.1)
      lib_int

def tot (p : Int × Int × Int × Int) : Int := p.1 + p.2.1 + p.2.2.1 + p.2.2.2

theorem Q_resp (k : Nat) (v : Nat → Nat → Nat) : ∀ j, Resp k (fun u => tot (Q k v j u))
  | 0 => fun u u' h => by
    show a0 k u + 0 + 0 + 0 = a0 k u' + 0 + 0 + 0
    have e : a0 k u = a0 k u' := by unfold a0; rw [LibAccZ6Dp.isZ_resp k u u' h]
    rw [e]
  | j + 1 => fun u u' h => by
    have ih := Q_resp k v j
    have e1 : Q k v j u = Q k v j u' := Q_eq j u u' h
    have e2 : Q k v j (sub u (cv 1 (v j))) = Q k v j (sub u' (cv 1 (v j))) :=
      Q_eq j _ _ (fun t ht => by show (u t + 5 * cv 1 (v j) t) % 6 = (u' t + 5 * cv 1 (v j) t) % 6; rw [h t ht])
    show tot ((Q k v j u).1 + (Q k v j (sub u (cv 1 (v j)))).2.2.2, (Q k v j u).2.1 + (Q k v j (sub u (cv 1 (v j)))).1,
      (Q k v j u).2.2.1 + (Q k v j (sub u (cv 1 (v j)))).2.1, (Q k v j u).2.2.2 + (Q k v j (sub u (cv 1 (v j)))).2.2.1) =
      tot ((Q k v j u').1 + (Q k v j (sub u' (cv 1 (v j)))).2.2.2, (Q k v j u').2.1 + (Q k v j (sub u' (cv 1 (v j)))).1,
      (Q k v j u').2.2.1 + (Q k v j (sub u' (cv 1 (v j)))).2.1, (Q k v j u').2.2.2 + (Q k v j (sub u' (cv 1 (v j)))).2.2.1)
    rw [e1, e2]
where
  Q_eq : ∀ (j : Nat) (u u' : Nat → Nat), Agree k u u' → Q k v j u = Q k v j u'
    | 0, u, u', h => by
      show (a0 k u, (0 : Int), (0 : Int), (0 : Int)) = (a0 k u', 0, 0, 0)
      have e : a0 k u = a0 k u' := by unfold a0; rw [LibAccZ6Dp.isZ_resp k u u' h]
      rw [e]
    | j + 1, u, u', h => by
      have e1 := Q_eq j u u' h
      have e2 : Q k v j (sub u (cv 1 (v j))) = Q k v j (sub u' (cv 1 (v j))) :=
        Q_eq j _ _ (fun t ht => by show (u t + 5 * cv 1 (v j) t) % 6 = (u' t + 5 * cv 1 (v j) t) % 6; rw [h t ht])
      show (_, _, _, _) = (_, _, _, _)
      rw [e1, e2]

theorem tot_succ (p s : Int × Int × Int × Int) :
    tot (p.1 + s.2.2.2, p.2.1 + s.1, p.2.2.1 + s.2.1, p.2.2.2 + s.2.2.1) = tot p + tot s := by
  unfold tot; show p.1 + s.2.2.2 + (p.2.1 + s.1) + (p.2.2.1 + s.2.1) + (p.2.2.2 + s.2.2.1) = _; lib_int

/-- **tot_sum.** The counts add up to 2^j. -/
theorem tot_sum (k : Nat) (v : Nat → Nat → Nat) : ∀ j, sumV k (fun u => tot (Q k v j u)) = Int.ofNat (2 ^ j)
  | 0 => by
    rw [sumV_congr k _ (fun u => cond (isZ' k u) (1 : Int) 0) (fun u => by
      show a0 k u + 0 + 0 + 0 = _
      show cond (isZ k u) (1 : Int) 0 + 0 + 0 + 0 = _
      rw [isZ_eq]; cases isZ' k u <;> rfl)]
    exact sum_ind k
  | j + 1 => by
    rw [sumV_congr k (fun u => tot (Q k v (j + 1) u)) (fun u => tot (Q k v j u) + tot (Q k v j (sub u (cv 1 (v j)))))
        (fun u => tot_succ (Q k v j u) (Q k v j (sub u (cv 1 (v j))))), sumV_add,
      sum_shift k (fun u => tot (Q k v j u)) (cv 1 (v j)) (Q_resp k v j), tot_sum k v j]
    show Int.ofNat (2 ^ j) + Int.ofNat (2 ^ j) = Int.ofNat (2 ^ j * 2)
    rw [Nat.mul_two]; rfl

open LibAccZ6Sos (Bd bd_cons)

theorem nn_sumVB : ∀ (k : Nat) (f : (Nat → Nat) → Int), (∀ u, Bd u → NN (f u)) → NN (sumV k f)
  | 0, _, h => h _ (fun _ => LibAccZ6Sum.six_pos)
  | k + 1, f, h => by
    have g : ∀ d, d < 6 → NN (sumV k (fun u => f (cons d u))) :=
      fun d hd => nn_sumVB k _ (fun u hu => h _ (bd_cons d hd u hu))
    show NN (sumV k (fun u => f (cons 0 u)) + sumV k (fun u => f (cons 1 u)) + sumV k (fun u => f (cons 2 u)) +
      sumV k (fun u => f (cons 3 u)) + sumV k (fun u => f (cons 4 u)) + sumV k (fun u => f (cons 5 u)))
    exact nn_add (nn_add (nn_add (nn_add (nn_add (g 0 (by decide)) (g 1 (by decide))) (g 2 (by decide))) (g 3 (by decide)))
      (g 4 (by decide))) (g 5 (by decide))

theorem pt_id (c0 c1 c2 c3 : Int) :
    2 * ((c0 - c2) * (c0 - c2) + (c1 - c3) * (c1 - c3)) - (c0 + c1 + c2 + c3) * (c0 + c1 + c2 + c3) =
    (c0 + c2 - c1 - c3) * (c0 + c2 - c1 - c3) - 8 * (c0 * c2) - 8 * (c1 * c3) := by lib_int

/-- No good pair: no residue carries two subsets whose sizes differ by 2 mod 4. -/
def NoGood (k : Nat) (v : Nat → Nat → Nat) (N : Nat) : Prop :=
  ∀ u, Bd u → (Q k v N u).1 * (Q k v N u).2.2.1 = 0 ∧ (Q k v N u).2.1 * (Q k v N u).2.2.2 = 0

theorem pt_bound (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (h : NoGood k v N) (u : Nat → Nat) (hu : Bd u) :
    NN (2 * ((A k v N u).1 * (A k v N u).1 + (A k v N u).2 * (A k v N u).2) - tot (Q k v N u) * tot (Q k v N u)) := by
  rw [(A_Q k v N u).1, (A_Q k v N u).2]
  unfold tot
  rw [pt_id, (h u hu).1, (h u hu).2]
  have e : ∀ z : Int, z - 8 * 0 - 8 * 0 = z := fun z => by lib_int
  rw [e]
  exact nn_sq _

theorem sumV_const : ∀ (k : Nat) (c : Int), sumV k (fun _ => c) = c * Int.ofNat (6 ^ k)
  | 0, c => by show c = c * 1; lib_int
  | k + 1, c => by
    show s6 (fun _ => sumV k (fun _ => c)) = c * Int.ofNat (6 ^ k * 6)
    rw [sumV_const k c]
    show c * Int.ofNat (6 ^ k) + c * Int.ofNat (6 ^ k) + c * Int.ofNat (6 ^ k) + c * Int.ofNat (6 ^ k) +
      c * Int.ofNat (6 ^ k) + c * Int.ofNat (6 ^ k) = c * (Int.ofNat (6 ^ k) * 6)
    lib_int

theorem pow6 : ∀ k : Nat, ∃ c : Nat, 6 ^ k = c + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := pow6 k
    exact ⟨c * 6 + 5, by show 6 ^ k * 6 = c * 6 + 5 + 1; rw [hc]; lib_nat⟩

theorem cs_id (K _F S : Int) (f : Int) : (K * f - S) * (K * f - S) = K * K * (f * f) + (-2 * K * S) * f + S * S := by lib_int

/-- **cauchy.** 6^k sum f^2 >= (sum f)^2. -/
theorem cauchy (k : Nat) (f : (Nat → Nat) → Int) :
    NN (Int.ofNat (6 ^ k) * sumV k (fun u => f u * f u) - sumV k f * sumV k f) := by
  obtain ⟨c, hc⟩ := pow6 k
  have h := nn_sumV k _ (fun u => nn_sq (Int.ofNat (6 ^ k) * f u - sumV k f))
  rw [sumV_congr k _ _ (fun u => cs_id (Int.ofNat (6 ^ k)) 0 (sumV k f) (f u)), sumV_add, sumV_add, sumV_cmul, sumV_cmul,
    sumV_const] at h
  refine nn_of_mul c _ ?_
  rw [← hc]
  have e : Int.ofNat (6 ^ k) * (Int.ofNat (6 ^ k) * sumV k (fun u => f u * f u) - sumV k f * sumV k f) =
      Int.ofNat (6 ^ k) * Int.ofNat (6 ^ k) * sumV k (fun u => f u * f u) + -2 * Int.ofNat (6 ^ k) * sumV k f * sumV k f +
        sumV k f * sumV k f * Int.ofNat (6 ^ k) := by lib_int
  rw [e]; exact h

theorem fin_id1 (K n T S : Int) : K * (2 * n - T) + (K * T - S) = 2 * K * n - S := by lib_int
theorem fin_id2 (K P F n G : Int) : 2 * K * (P - F * n) + F * (2 * K * n - G) = 2 * K * P - F * G := by lib_int

/-- **low_bound.** Without a good pair, 2 * 6^k * |a_N|^2 >= 4^N. -/
theorem low_bound (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (h : NoGood k v N) :
    NN (2 * Int.ofNat (6 ^ k) * nrm k v N - Int.ofNat (2 ^ N) * Int.ofNat (2 ^ N)) := by
  have h1 := nn_sumVB k _ (pt_bound k v N h)
  rw [sumV_sub, sumV_cmul] at h1
  have h2 := cauchy k (fun u => tot (Q k v N u))
  rw [tot_sum] at h2
  have h3 := nn_add (nn_cmul (6 ^ k) h1) h2
  rw [fin_id1] at h3
  exact h3

/-- **zs_lin.** Without a good pair, 16^N <= 2 * 6^k * 15^N. -/
theorem zs_lin (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (h : NoGood k v N) :
    NN (2 * Int.ofNat (6 ^ k) * Int.ofNat (15 ^ N) - Int.ofNat (4 ^ N) * (Int.ofNat (2 ^ N) * Int.ofNat (2 ^ N))) := by
  have h3 := nn_add (nn_cmul (2 * 6 ^ k) (nrm_iter k v N)) (nn_cmul (4 ^ N) (low_bound k v N h))
  rw [show Int.ofNat (2 * 6 ^ k) = 2 * Int.ofNat (6 ^ k) from rfl, fin_id2] at h3
  exact h3

end LibAccZ6Low

#print axioms LibAccZ6Low.A_Q
#print axioms LibAccZ6Low.Q_resp
#print axioms LibAccZ6Low.tot_succ
#print axioms LibAccZ6Low.tot_sum
#print axioms LibAccZ6Low.nn_sumVB
#print axioms LibAccZ6Low.pt_id
#print axioms LibAccZ6Low.pt_bound
#print axioms LibAccZ6Low.sumV_const
#print axioms LibAccZ6Low.pow6
#print axioms LibAccZ6Low.cs_id
#print axioms LibAccZ6Low.cauchy
#print axioms LibAccZ6Low.fin_id1
#print axioms LibAccZ6Low.fin_id2
#print axioms LibAccZ6Low.low_bound
#print axioms LibAccZ6Low.zs_lin
