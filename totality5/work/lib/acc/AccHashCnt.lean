import lib.acc.AccHashSum
import lib.acc.AccSignQ
/-
  lib/acc/AccHashCnt.lean — T46 shared library, P vs NP cell 5' (round 371, wall W60: counts for the hash family).
  The family X_{α,β} = {j : (α j + β) mod M < K}, α, β < M = m + 1. One point lies in exactly M K members
  (one_cnt); two points u < v = u + e + 1 lie together in exactly K^2 members when (e + 1) ι = e' M + 1 for some ι
  (pair_cnt) — e.g. M = n! + 1 and ι = e q + 1 (AccHashSum.inv_eq). Proofs: shift reindexing in β, truncation, swap,
  and multiplicative reindexing in α with the explicit inverse.
    gsum_const, gsum_trunc, cnt_lt, shift_re, mul_re, inner_pair, one_cnt, pair_cnt
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccHashCnt
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap reindex)
open LibAccSignQ (blt_lt blt_ge)

def ind (b : Bool) : Nat := cond b 1 0

theorem gsum_const (c : Nat) : ∀ N, gsum (fun _ => c) N = N * c
  | 0 => (Nat.zero_mul c).symm
  | N + 1 => by
    show gsum (fun _ => c) N + c = (N + 1) * c
    rw [gsum_const c N, Nat.succ_mul]

theorem gsum_trunc (f : Nat → Nat) (K : Nat) (hz : ∀ y, K ≤ y → f y = 0) : ∀ d, gsum f (K + d) = gsum f K
  | 0 => rfl
  | d + 1 => by
    show gsum f (K + d) + f (K + d) = gsum f K
    rw [gsum_trunc f K hz d, hz (K + d) (Nat.le_add_right K d), Nat.add_zero]

theorem cnt_lt (K : Nat) : ∀ N, K ≤ N → gsum (fun y => ind (Nat.blt y K)) N = K := by
  have low : ∀ m, m ≤ K → gsum (fun y => ind (Nat.blt y K)) m = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show gsum (fun y => ind (Nat.blt y K)) m + ind (Nat.blt m K) = m + 1
      rw [ih (Nat.le_of_succ_le hm), blt_lt hm]
      rfl
  intro N hN
  match Nat.le.dest hN with
  | ⟨d, hd⟩ =>
    rw [← hd, gsum_trunc _ K (fun y hy => by
      match Nat.le.dest hy with
      | ⟨t, ht⟩ => rw [← ht, blt_ge K t]; rfl) d, low K (Nat.le_refl K)]

theorem pos (m : Nat) : 0 < m + 1 := Nat.succ_pos m

/-- **Shift reindexing:** β ↦ (c + β) mod M is a bijection of [0, M). -/
theorem shift_re (m c : Nat) (g : Nat → Nat) :
    gsum (fun b => g (md (m + 1) (c + b))) (m + 1) = gsum g (m + 1) := by
  apply reindex (fun b => md (m + 1) (c + b)) (fun y => md (m + 1) (y + m * c)) g (m + 1)
  · intro x _; exact md_lt (pos m) _
  · intro y _; exact md_lt (pos m) _
  · intro x hx
    show md (m + 1) (md (m + 1) (c + x) + m * c) = x
    rw [md_add_l (pos m), show c + x + m * c = x + (m + 1) * c by lib_nat, md_add_mul (pos m), md_of_lt (pos m) hx]
  · intro y hy
    show md (m + 1) (c + md (m + 1) (y + m * c)) = y
    rw [md_add_r (pos m), show c + (y + m * c) = y + (m + 1) * c by lib_nat, md_add_mul (pos m), md_of_lt (pos m) hy]

/-- **Multiplicative reindexing:** α ↦ (t + α δ) mod M is a bijection of [0, M) when δ ι = e M + 1. -/
theorem mul_re (m t δ ι e : Nat) (hd : δ * ι = e * (m + 1) + 1) (g : Nat → Nat) :
    gsum (fun a => g (md (m + 1) (t + a * δ))) (m + 1) = gsum g (m + 1) := by
  apply reindex (fun a => md (m + 1) (t + a * δ)) (fun y => md (m + 1) ((y + m * t) * ι)) g (m + 1)
  · intro x _; exact md_lt (pos m) _
  · intro y _; exact md_lt (pos m) _
  · intro x hx
    show md (m + 1) ((md (m + 1) (t + x * δ) + m * t) * ι) = x
    rw [← md_mul_l (pos m) (md (m + 1) (t + x * δ) + m * t) ι, md_add_l (pos m), md_mul_l (pos m),
      show (t + x * δ + m * t) * ι = x * (δ * ι) + (m + 1) * (t * ι) by lib_nat, hd,
      show x * (e * (m + 1) + 1) + (m + 1) * (t * ι) = x + (m + 1) * (x * e + t * ι) by lib_nat,
      md_add_mul (pos m), md_of_lt (pos m) hx]
  · intro y hy
    show md (m + 1) (t + md (m + 1) ((y + m * t) * ι) * δ) = y
    rw [show t + md (m + 1) ((y + m * t) * ι) * δ = t + δ * md (m + 1) ((y + m * t) * ι) by
        rw [Nat.mul_comm (md (m + 1) ((y + m * t) * ι)) δ]]
    have e1 : md (m + 1) (t + δ * md (m + 1) ((y + m * t) * ι)) = md (m + 1) (t + δ * ((y + m * t) * ι)) := by
      rw [← md_add_r (pos m) t (δ * md (m + 1) ((y + m * t) * ι)), ← md_add_r (pos m) t (δ * ((y + m * t) * ι))]
      have e2 : md (m + 1) (δ * md (m + 1) ((y + m * t) * ι)) = md (m + 1) (δ * ((y + m * t) * ι)) := by
        rw [Nat.mul_comm δ (md (m + 1) ((y + m * t) * ι)), md_mul_l (pos m), Nat.mul_comm]
      rw [e2]
    rw [e1, show t + δ * ((y + m * t) * ι) = t + (y + m * t) * (δ * ι) by lib_nat, hd,
      show t + (y + m * t) * (e * (m + 1) + 1) = y + (m + 1) * (t + (y + m * t) * e) by lib_nat,
      md_add_mul (pos m), md_of_lt (pos m) hy]

/-- **One point:** u lies in exactly M K members. -/
theorem one_cnt (m K u : Nat) (hK : K ≤ m + 1) :
    gsum (fun a => gsum (fun b => ind (Nat.blt (md (m + 1) (a * u + b)) K)) (m + 1)) (m + 1) = (m + 1) * K := by
  rw [gsum_congr _ (fun _ => K) (m + 1) (fun a _ => by
    show gsum (fun b => (fun y => ind (Nat.blt y K)) (md (m + 1) (a * u + b))) (m + 1) = K
    rw [shift_re m (a * u) (fun y => ind (Nat.blt y K)), cnt_lt K (m + 1) hK]), gsum_const]

theorem inner_pair (m K a u e : Nat) (hK : K ≤ m + 1) :
    gsum (fun b => ind (Nat.blt (md (m + 1) (a * u + b)) K && Nat.blt (md (m + 1) (a * (u + e + 1) + b)) K)) (m + 1)
      = gsum (fun y => ind (Nat.blt (md (m + 1) (y + a * (e + 1))) K)) K := by
  have h1 : ∀ b, (Nat.blt (md (m + 1) (a * u + b)) K && Nat.blt (md (m + 1) (a * (u + e + 1) + b)) K)
      = (fun y => Nat.blt y K && Nat.blt (md (m + 1) (y + a * (e + 1))) K) (md (m + 1) (a * u + b)) := by
    intro b
    show _ = (Nat.blt (md (m + 1) (a * u + b)) K && Nat.blt (md (m + 1) (md (m + 1) (a * u + b) + a * (e + 1))) K)
    rw [md_add_l (pos m), show a * u + b + a * (e + 1) = a * (u + e + 1) + b by lib_nat]
  rw [gsum_congr _ (fun b => (fun y => ind (Nat.blt y K && Nat.blt (md (m + 1) (y + a * (e + 1))) K))
      (md (m + 1) (a * u + b))) (m + 1) (fun b _ => by show ind _ = ind _; rw [h1 b]),
    shift_re m (a * u) (fun y => ind (Nat.blt y K && Nat.blt (md (m + 1) (y + a * (e + 1))) K))]
  match Nat.le.dest hK with
  | ⟨d, hd⟩ =>
    rw [← hd, gsum_trunc _ K (fun y hy => by
      match Nat.le.dest hy with
      | ⟨t, ht⟩ => rw [← ht, blt_ge K t]; rfl) d]
    apply gsum_congr
    intro y hy
    show ind (Nat.blt y K && _) = _
    rw [blt_lt hy]
    rfl

/-- **Two points** u < u + e + 1 lie together in exactly K^2 members when (e + 1) ι = e' M + 1. -/
theorem pair_cnt (m K u e ι e' : Nat) (hK : K ≤ m + 1) (hd : (e + 1) * ι = e' * (m + 1) + 1) :
    gsum (fun a => gsum (fun b => ind (Nat.blt (md (m + 1) (a * u + b)) K
      && Nat.blt (md (m + 1) (a * (u + e + 1) + b)) K)) (m + 1)) (m + 1) = K * K := by
  rw [gsum_congr _ (fun a => gsum (fun y => ind (Nat.blt (md (m + 1) (y + a * (e + 1))) K)) K) (m + 1)
      (fun a _ => inner_pair m K a u e hK),
    gsum_swap (fun a y => ind (Nat.blt (md (m + 1) (y + a * (e + 1))) K)) K (m + 1),
    gsum_congr _ (fun _ => K) K (fun y _ => by
      show gsum (fun a => (fun z => ind (Nat.blt z K)) (md (m + 1) (y + a * (e + 1)))) (m + 1) = K
      rw [mul_re m y (e + 1) ι e' hd (fun z => ind (Nat.blt z K)), cnt_lt K (m + 1) hK]),
    gsum_const]

end LibAccHashCnt

#print axioms LibAccHashCnt.gsum_const
#print axioms LibAccHashCnt.gsum_trunc
#print axioms LibAccHashCnt.cnt_lt
#print axioms LibAccHashCnt.pos
#print axioms LibAccHashCnt.shift_re
#print axioms LibAccHashCnt.mul_re
#print axioms LibAccHashCnt.one_cnt
#print axioms LibAccHashCnt.inner_pair
#print axioms LibAccHashCnt.pair_cnt
