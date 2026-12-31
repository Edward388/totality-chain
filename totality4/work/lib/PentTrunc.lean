/-
  lib/PentTrunc.lean — T46 shared library (G1082d): Euler's pentagonal theorem, truncated.

  In R[X]/(X^{r+1}) with N = 2r + 1:
    pent_trunc   (X; X)_{3N} = Σ_{k≤N} (−1)ᵏ X^{k(3k+1)/2} + Σ_{k<N+1} (−1)^{k+1} X^{(k+1)(3k+2)/2}
                 (exponents written 3tri k + 2k and 3tri(k+1) + k + 1)
  i.e. Π_{n≥1}(1 − Xⁿ) = Σ_{j∈ℤ} (−1)ʲ X^{j(3j+1)/2} in degrees ≤ r.
  Chain: PentSplit (residues mod 3), PentRothe (two q-binomial expansions), DiagSum.diag_split, PentCoeff (diagonals in closed form),
  QPoch.qp_gb_one_nil and JTPSum.qp_tail ((X³;X³)·[2N; N+j] = 1 for j ≤ r). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentCoeff
import lib.DiagSum
import lib.LCUnimodal

namespace LibPentTrunc
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibMacMahon LibPentSplit LibPentRothe
  LibPentDiag LibPentCoeff LibJTPSum LibDiagSum

variable {R : Type} (K : CRing R) (r : Nat)

theorem x_nil (d : Nat) (hd : r ≤ d + d + d) : ∀ n, d < n → pw (tpR K r) (pw (tpR K r) (X K r) 3) n = (tpR K r).zero := by
  intro n hn
  rw [pw_pw, show 3 * n = n + n + n by lib_nat]
  apply X_pow_high K r
  have h3 : d + d + d < n + n + n := Nat.add_lt_add (Nat.add_lt_add hn hn) hn
  exact Nat.lt_of_le_of_lt hd h3

/-- (X³;X³)_N · [2N; N+j]_{X³} = 1 in R[X]/(X^{r+1}) when N = j + d, r < d. -/
theorem collapse (j d : Nat) (hd : r < d) :
    (tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (j + d))
      (gb (tpR K r) (pw (tpR K r) (X K r) 3) ((j + d) + (j + d)) ((j + d) + j)) = (tpR K r).one := by
  have ht := qp_tail (tpR K r) (pw (tpR K r) (X K r) 3) (j + d)
    (x_nil K r (j + d) (Nat.le_trans (Nat.le_of_lt hd) (Nat.le_trans (Nat.le_add_left d j) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))) j
  rw [← ht, show (j + d) + (j + d) = ((j + d) + j) + d by lib_nat]
  exact qp_gb_one_nil (tpR K r) d (pw (tpR K r) (X K r) 3)
    (x_nil K r d (Nat.le_trans (Nat.le_of_lt hd) (Nat.le_trans (Nat.le_add_right d d) (Nat.le_add_right _ _)))) ((j + d) + j)

theorem le_cancel_l (a : Nat) : ∀ {x y : Nat}, a + x ≤ a + y → x ≤ y := by
  intro x y h
  have h' : x + a ≤ y + a := by rw [Nat.add_comm x a, Nat.add_comm y a]; exact h
  exact LibLCUnimodal.le_cancel_add_right a h'

theorem big_gap (k d : Nat) (hk : k ≤ r) (hd : r + r + 1 = k + d) : r < d := by
  have h1 : k + d ≤ r + d := Nat.add_le_add_right hk d
  rw [← hd] at h1
  exact le_cancel_l r (show r + (r + 1) ≤ r + d from h1)

theorem Xz (n : Nat) (h : r < n) : pw (tpR K r) (X K r) n = (tpR K r).zero := X_pow_high K r n h

/-- **Plus diagonals**: (X³;X³)_N · diagP N k = (−1)ᵏ X^{e⁺(k)}. -/
theorem termPP (k : Nat) (hk : k ≤ r + r + 1) :
    (tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (r + r + 1)) (diagP (tpR K r) (X K r) (r + r + 1) k)
      = (tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k) (pw (tpR K r) (X K r) (tri k + tri k + tri k + (k + k))) := by
  rw [diagP_tp K r (r + r + 1) k hk]
  unfold rP
  cases Nat.lt_or_ge r k with
  | inl hrk =>
    rw [Xz K r _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hrk (Nat.le_add_right k k)) (Nat.le_add_left _ _))]
    lib_ring
  | inr hkr =>
    obtain ⟨d, hd⟩ := exists_add hk
    have hc := collapse K r k d (big_gap r k d hkr hd)
    rw [hd]
    rw [show (tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (k + d))
          ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k)
            ((tpR K r).mul (pw (tpR K r) (X K r) (tri k + tri k + tri k + (k + k)))
              (gb (tpR K r) (pw (tpR K r) (X K r) 3) ((k + d) + (k + d)) ((k + d) + k))))
        = (tpR K r).mul ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k) (pw (tpR K r) (X K r) (tri k + tri k + tri k + (k + k))))
            ((tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (k + d))
              (gb (tpR K r) (pw (tpR K r) (X K r) 3) ((k + d) + (k + d)) ((k + d) + k))) by lib_ring, hc]
    lib_ring

/-- **Minus diagonals**: (X³;X³)_N · diagM N k = (−1)^{k+1} X^{e⁻(k)}. -/
theorem termMM (k : Nat) (hk : k ≤ r + r + 1) :
    (tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (r + r + 1)) (diagM (tpR K r) (X K r) (r + r + 1) k)
      = (tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) (k + 1))
          (pw (tpR K r) (X K r) (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1))) := by
  cases Nat.lt_or_ge k (r + r + 1) with
  | inl hlt =>
    rw [diagM_tp K r (r + r + 1) k (Nat.succ_le_of_lt hlt)]
    unfold rM
    cases Nat.lt_or_ge r (k + 1) with
    | inl hrk =>
      rw [Xz K r _ (Nat.lt_of_lt_of_le hrk (Nat.le_add_left _ _))]
      lib_ring
    | inr hkr =>
      obtain ⟨d, hd⟩ := exists_add (Nat.succ_le_of_lt hlt)
      have hc := collapse K r (k + 1) d (big_gap r (k + 1) d hkr hd)
      rw [hd]
      rw [show (tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (k + 1 + d))
            ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) (k + 1))
              ((tpR K r).mul (pw (tpR K r) (X K r) (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)))
                (gb (tpR K r) (pw (tpR K r) (X K r) 3) ((k + 1 + d) + (k + 1 + d)) ((k + 1 + d) + (k + 1)))))
          = (tpR K r).mul ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) (k + 1))
                (pw (tpR K r) (X K r) (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1))))
              ((tpR K r).mul (qp (tpR K r) (pw (tpR K r) (X K r) 3) (k + 1 + d))
                (gb (tpR K r) (pw (tpR K r) (X K r) 3) ((k + 1 + d) + (k + 1 + d)) ((k + 1 + d) + (k + 1)))) by lib_ring, hc]
      lib_ring
  | inr hge =>
    have hkN : k = r + r + 1 := Nat.le_antisymm hk hge
    have hz : diagM (tpR K r) (X K r) (r + r + 1) k = (tpR K r).zero := by
      unfold diagM
      rw [sum_ext (toSemi (tpR K r)) _ (fun _ => (tpR K r).zero) (fun a => by
        unfold bP
        rw [gb_above (tpR K r) _ (r + r + 1) (a + k + 1) (by rw [hkN]; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))]
        lib_ring)]
      exact sum_zero (toSemi (tpR K r)) _
    have hr : r < k + 1 := by rw [hkN]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right r r) (Nat.le_succ _))
    rw [hz, Xz K r (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)) (Nat.lt_of_lt_of_le hr (Nat.le_add_left _ _))]
    lib_ring

/-- **Euler's pentagonal theorem (truncated)**: in R[X]/(X^{r+1}), with N = 2r + 1,
    (X;X)_{3N} = Σ_{k≤N} (−1)ᵏ X^{k(3k+1)/2} + Σ_{k≤N} (−1)^{k+1} X^{(k+1)(3k+2)/2}. -/
theorem pent_trunc :
    qp (tpR K r) (X K r) ((r + r + 1) + (r + r + 1) + (r + r + 1))
      = (tpR K r).add
          (sum (toSemi (tpR K r)) (fun k => (tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k)
            (pw (tpR K r) (X K r) (tri k + tri k + tri k + (k + k)))) (rng (r + r + 1 + 1)))
          (sum (toSemi (tpR K r)) (fun k => (tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) (k + 1))
            (pw (tpR K r) (X K r) (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)))) (rng (r + r + 1 + 1))) := by
  let T := tpR K r
  let N := r + r + 1
  rw [pent_split T (X K r) N, od_split T (X K r) N, half2 T (X K r) N, half1 T (X K r) N]
  have hD := diag_split T (fun a b => T.mul (aP T (X K r) N a) (bP T (X K r) N b)) (N + 1)
    (fun a b ha => by
      show T.mul (T.mul (T.mul (pw T (pw T (X K r) 3) (tri a)) (gb T (pw T (X K r) 3) N a)) (pw T (T.neg (T.mul (X K r) (X K r))) a)) _ = T.zero
      rw [gb_above T _ N a ha]; lib_ring)
    (fun a b hb => by
      show T.mul _ (T.mul (T.mul (pw T (pw T (X K r) 3) (tri b)) (gb T (pw T (X K r) 3) N b)) (pw T (T.neg (X K r)) b)) = T.zero
      rw [gb_above T _ N b hb]; lib_ring)
  have e0 : T.mul (sum (toSemi T) (fun i => T.mul (T.mul (pw T (pw T (X K r) 3) (tri i)) (gb T (pw T (X K r) 3) N i)) (pw T (T.neg (T.mul (X K r) (X K r))) i)) (rng (N + 1)))
        (sum (toSemi T) (fun j => T.mul (T.mul (pw T (pw T (X K r) 3) (tri j)) (gb T (pw T (X K r) 3) N j)) (pw T (T.neg (X K r)) j)) (rng (N + 1)))
      = D T (fun a b => T.mul (aP T (X K r) N a) (bP T (X K r) N b)) (N + 1) :=
    sum_mul_sum (toSemi T) _ _ _ _
  rw [e0, hD]
  show T.mul (qp T (pw T (X K r) 3) N)
      (T.add (sum (toSemi T) (fun k => diagP T (X K r) N k) (rng (N + 1))) (sum (toSemi T) (fun k => diagM T (X K r) N k) (rng (N + 1)))) = _
  rw [show ∀ a b c : TP R r, T.mul a (T.add b c) = T.add (T.mul a b) (T.mul a c) from fun a b c => by lib_ring]
  have m1 : T.mul (qp T (pw T (X K r) 3) N) (sum (toSemi T) (fun k => diagP T (X K r) N k) (rng (N + 1)))
      = sum (toSemi T) (fun k => T.mul (qp T (pw T (X K r) 3) N) (diagP T (X K r) N k)) (rng (N + 1)) := mul_sum (toSemi T) _ _ _
  have m2 : T.mul (qp T (pw T (X K r) 3) N) (sum (toSemi T) (fun k => diagM T (X K r) N k) (rng (N + 1)))
      = sum (toSemi T) (fun k => T.mul (qp T (pw T (X K r) 3) N) (diagM T (X K r) N k)) (rng (N + 1)) := mul_sum (toSemi T) _ _ _
  rw [m1, m2]
  rw [sum_ext_mem (toSemi T) _ _ _ (fun k hk => termPP K r k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))),
    sum_ext_mem (toSemi T) _ _ _ (fun k hk => termMM K r k (Nat.le_of_lt_succ (LibBinom.mem_rng hk)))]

end LibPentTrunc

#print axioms LibPentTrunc.collapse
#print axioms LibPentTrunc.termPP
#print axioms LibPentTrunc.termMM
#print axioms LibPentTrunc.pent_trunc

#print axioms LibPentTrunc.x_nil
#print axioms LibPentTrunc.le_cancel_l
#print axioms LibPentTrunc.big_gap
#print axioms LibPentTrunc.Xz
