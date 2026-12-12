/-
  lib/SimpCobCob.lean — T46 shared library: δδ = 0 for the simplicial coboundary of agent1's lang/SimpCob
  (agent1 SC S4c–S4d: cohomology of the triangulation; with lib/SimpCap also ∂∂ = 0 in paired form).
    del_del       i ≤ j ⇒ del (del σ i) j = del (del σ (j + 1)) i     (simplicial identity)
    dd_aux        Σ_(i<m+1) Σ_(j<m) (−1)^i (−1)^j f i j = 0 when f i j = f (j + 1) i for i ≤ j < m
    cob_cob       δ_(n+1) (δ_n ψ) = 0
    bd_bd         ⟨ψ, ∂_n (∂_(n+1) γ)⟩ = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCap

namespace LibSimpCobCob
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap

theorem del_del {α : Type} : ∀ (σ : List α) (i j : Nat), i ≤ j → del (del σ i) j = del (del σ (j + 1)) i
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: l, i + 1, j + 1, h => by
    show x :: del (del l i) j = x :: del (del l (j + 1)) i
    rw [del_del l i j (Nat.le_of_succ_le_succ h)]

variable {R : Type} (K : CRing R)

def hh (f : Nat → Nat → R) (i j : Nat) : R := K.mul (sg K i) (K.mul (sg K j) (f i j))

def DS (f : Nat → Nat → R) (m : Nat) : R :=
  sum (toSemi K) (fun i => sum (toSemi K) (fun j => hh K f i j) (rng m)) (rng (m + 1))

theorem dd_aux (f : Nat → Nat → R) : ∀ m, (∀ i j, i ≤ j → j < m → f i j = f (j + 1) i) → DS K f m = K.zero
  | 0, _ => by show K.add K.zero K.zero = K.zero; lib_ring
  | m + 1, hf => by
    have ih := dd_aux f m (fun i j hij hj => hf i j hij (Nat.lt_succ_of_lt hj))
    have e1 : DS K f (m + 1) = sum (toSemi K) (fun i => K.add (sum (toSemi K) (fun j => hh K f i j) (rng m)) (hh K f i m))
        (rng (m + 1 + 1)) :=
      sum_ext (toSemi K) _ _ (fun i => sum_rng_succ (toSemi K) (fun j => hh K f i j) m) _
    have e2 : sum (toSemi K) (fun i => K.add (sum (toSemi K) (fun j => hh K f i j) (rng m)) (hh K f i m)) (rng (m + 1 + 1))
        = K.add (sum (toSemi K) (fun i => sum (toSemi K) (fun j => hh K f i j) (rng m)) (rng (m + 1 + 1)))
            (sum (toSemi K) (fun i => hh K f i m) (rng (m + 1 + 1))) :=
      sum_add (toSemi K) _ _ _
    have e3 : sum (toSemi K) (fun i => sum (toSemi K) (fun j => hh K f i j) (rng m)) (rng (m + 1 + 1))
        = K.add (DS K f m) (sum (toSemi K) (fun j => hh K f (m + 1) j) (rng m)) :=
      sum_rng_succ (toSemi K) _ (m + 1)
    have e4 : sum (toSemi K) (fun i => hh K f i m) (rng (m + 1 + 1))
        = K.add (sum (toSemi K) (fun i => hh K f i m) (rng (m + 1))) (hh K f (m + 1) m) :=
      sum_rng_succ (toSemi K) _ (m + 1)
    have e5 : sum (toSemi K) (fun j => hh K f (m + 1) j) (rng (m + 1))
        = K.add (sum (toSemi K) (fun j => hh K f (m + 1) j) (rng m)) (hh K f (m + 1) m) :=
      sum_rng_succ (toSemi K) _ m
    have e6 : sum (toSemi K) (fun j => hh K f (m + 1) j) (rng (m + 1))
        = K.neg (sum (toSemi K) (fun i => hh K f i m) (rng (m + 1))) := by
      rw [← sum_neg]
      exact sum_ext_lt K _ _ (m + 1) (fun j hj => by
        show K.mul (K.neg (sg K m)) (K.mul (sg K j) (f (m + 1) j)) = K.neg (K.mul (sg K j) (K.mul (sg K m) (f j m)))
        rw [hf j m (Nat.le_of_lt_succ hj) (Nat.lt_succ_self m)]; lib_ring)
    have e7 : K.add (sum (toSemi K) (fun j => hh K f (m + 1) j) (rng m)) (hh K f (m + 1) m)
        = K.neg (sum (toSemi K) (fun i => hh K f i m) (rng (m + 1))) := e5.symm.trans e6
    rw [e1, e2, e3, e4, ih]
    calc K.add (K.add K.zero (sum (toSemi K) (fun j => hh K f (m + 1) j) (rng m)))
          (K.add (sum (toSemi K) (fun i => hh K f i m) (rng (m + 1))) (hh K f (m + 1) m))
        = K.add (K.add (sum (toSemi K) (fun j => hh K f (m + 1) j) (rng m)) (hh K f (m + 1) m))
            (sum (toSemi K) (fun i => hh K f i m) (rng (m + 1))) := by lib_ring
      _ = K.zero := by rw [e7]; lib_ring

/-- **δδ = 0.** -/
theorem cob_cob (n : Nat) (ψ : List Nat → R) (σ : List Nat) : cob K (n + 1) (cob K n ψ) σ = K.zero := by
  have e : cob K (n + 1) (cob K n ψ) σ = DS K (fun i j => ψ (del (del σ i) j)) (n + 1) :=
    sum_ext (toSemi K) _ _ (fun i => mul_sum (toSemi K) (sg K i) (fun j => K.mul (sg K j) (ψ (del (del σ i) j))) _) _
  rw [e]
  exact dd_aux K _ (n + 1) (fun i j hij _ => by rw [del_del σ i j hij])

theorem ev_zero : ∀ γ : Chn R, ev K (fun _ => K.zero) γ = K.zero
  | [] => rfl
  | e :: γ => by
    rw [ev_cons, ev_zero γ]
    show K.add (K.mul e.2 K.zero) K.zero = K.zero; lib_ring

/-- **∂∂ = 0** (paired with any cochain). -/
theorem bd_bd (n : Nat) (ψ : List Nat → R) (γ : Chn R) : ev K ψ (bdc K n (bdc K (n + 1) γ)) = K.zero := by
  rw [ev_bd, ev_bd]
  rw [ev_ext K (fun σ => cob_cob K n ψ σ) γ]
  exact ev_zero K γ

end LibSimpCobCob

#print axioms LibSimpCobCob.del_del
#print axioms LibSimpCobCob.dd_aux
#print axioms LibSimpCobCob.cob_cob
#print axioms LibSimpCobCob.bd_bd
