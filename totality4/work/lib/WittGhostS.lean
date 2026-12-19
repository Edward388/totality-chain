/-
  lib/WittGhostS.lean — T46 shared library: ghost components of Witt vectors over a commutative ring up to equivalence
  (lib/CReal's SRing) and of the Witt operations of lib/WittSR.
    sumR, pwS            finite sums and powers in S
    ghostS S k x n       w_n(x) = Σ_(i ≤ n) p^i x_i^(p^(n−i))
    ghostS_congr         it depends only on x_0, …, x_n, up to the equivalence
    ghost_shm            maps that respect the operations up to equivalence respect ghost components
    ghost_opS            w_n(E at X) ≈ E at the ghost components w_n(X)
    ghost_add_s, ghost_mul_s, ghost_neg_s
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittZero

namespace LibWittGhostS
open DetChain LibRing LibSum LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibCReal LibSRingEv
  LibWittSR LibWittZero LibWittExist

variable {T : Type} (S : SRing T)

/-- Σ_(i < m) f i. -/
def sumR (f : Nat → T) : Nat → T
  | 0 => S.zero
  | m + 1 => S.add (sumR f m) (f m)

def pwS (a : T) : Nat → T
  | 0 => S.one
  | n + 1 => S.mul (pwS a n) a

theorem sumR_congr (f g : Nat → T) : ∀ m, (∀ i, i < m → S.eqv (f i) (g i)) → S.eqv (sumR S f m) (sumR S g m)
  | 0, _ => S.refl _
  | m + 1, h => S.add_congr (sumR_congr f g m (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem pwS_congr {a b : T} (h : S.eqv a b) : ∀ n, S.eqv (pwS S a n) (pwS S b n)
  | 0 => S.refl _
  | n + 1 => S.mul_congr (pwS_congr h n) h

/-- **Ghost components.** -/
def ghostS (k : Nat) (x : Nat → T) (n : Nat) : T :=
  sumR S (fun i => S.mul (pwS S (natS S (k + 2)) i) (pwS S (x i) (Nat.pow (k + 2) (n - i)))) (n + 1)

theorem ghostS_congr (k : Nat) (x y : Nat → T) (n : Nat) (h : ∀ i, i < n + 1 → S.eqv (x i) (y i)) :
    S.eqv (ghostS S k x n) (ghostS S k y n) :=
  sumR_congr S _ _ (n + 1) (fun i hi => S.mul_congr (S.refl _) (pwS_congr S (h i hi) _))

section Shm
variable {R : Type} {K : CRing R} (φ : SHm K S)

theorem shm_pw (a : R) : ∀ n, S.eqv (φ.f (pw K a n)) (pwS S (φ.f a) n)
  | 0 => φ.one
  | n + 1 => S.trans (φ.mul _ _) (S.mul_congr (shm_pw a n) (S.refl _))

theorem shm_sum (g : Nat → R) : ∀ m, S.eqv (φ.f (sum (toSemi K) g (rng m))) (sumR S (fun i => φ.f (g i)) m)
  | 0 => φ.zero
  | m + 1 => by
    rw [sum_rng_succ]
    exact S.trans (φ.add _ _) (S.add_congr (shm_sum g m) (S.refl _))

/-- **Maps respect ghost components.** -/
theorem ghost_shm (k : Nat) (x : Nat → R) (n : Nat) : S.eqv (φ.f (ghost K k x n)) (ghostS S k (fun i => φ.f (x i)) n) :=
  S.trans (shm_sum S φ _ (n + 1)) (sumR_congr S _ _ (n + 1) (fun i _ =>
    S.trans (φ.mul _ _) (S.mul_congr (S.trans (shm_pw S φ _ i) (pwS_congr S (shm_castN S φ (k + 2)) i)) (shm_pw S φ _ _))))

end Shm

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **The ghost components of E at X.** -/
theorem ghost_opS (E : Ex) (X : V3 → Nat → T) (n : Nat) :
    S.eqv (ghostS S k (opS hp S E X) n) (evES S (fun j => ghostS S k (X j) n) E) := by
  let B := tw hp (3 * (n + 1))
  let φ := evTS S hp (asg X) (3 * (n + 1))
  have e : ∀ i, i < n + 1 → S.eqv (opS hp S E X i) (φ.f (wc B.F (Ph B.K k E (VV hp n)) i)) := fun i hi =>
    S.symm (S.trans (op_nat_s hp S B.F φ E (VV hp n) (adm_vv hp n E) i)
      (op_ext_s hp S E _ _ i (fun j' i' h' => ev_vv_s hp S X n j' i' (Nat.lt_of_lt_of_le h' hi))))
  refine S.trans (ghostS_congr S k _ _ n e) (S.trans (S.symm (ghost_shm S φ k _ n)) ?_)
  rw [wc_ghost B.F hp _ (adm_vv hp n E) n]
  refine S.trans (evES_shm S φ _ E) (evES_congr S _ _ (fun j => ?_) E)
  exact S.trans (ghost_shm S φ k _ n) (ghostS_congr S k _ _ n (fun i hi => ev_vv_s hp S X n j i hi))

theorem ghost_add_s (a b : Nat → T) (n : Nat) :
    S.eqv (ghostS S k (wadd_s hp S a b) n) (S.add (ghostS S k a n) (ghostS S k b n)) := ghost_opS S hp _ _ n

theorem ghost_mul_s (a b : Nat → T) (n : Nat) :
    S.eqv (ghostS S k (wmul_s hp S a b) n) (S.mul (ghostS S k a n) (ghostS S k b n)) := ghost_opS S hp _ _ n

theorem ghost_neg_s (a : Nat → T) (n : Nat) :
    S.eqv (ghostS S k (wneg_s hp S a) n) (S.neg (ghostS S k a n)) := ghost_opS S hp _ _ n

end LibWittGhostS

#print axioms LibWittGhostS.sumR
#print axioms LibWittGhostS.pwS
#print axioms LibWittGhostS.sumR_congr
#print axioms LibWittGhostS.pwS_congr
#print axioms LibWittGhostS.ghostS
#print axioms LibWittGhostS.ghostS_congr
#print axioms LibWittGhostS.shm_pw
#print axioms LibWittGhostS.shm_sum
#print axioms LibWittGhostS.ghost_shm
#print axioms LibWittGhostS.ghost_opS
#print axioms LibWittGhostS.ghost_add_s
#print axioms LibWittGhostS.ghost_mul_s
#print axioms LibWittGhostS.ghost_neg_s
