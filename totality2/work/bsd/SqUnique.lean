/-
  bsd/SqUnique.lean — T39 (goal G289e-6f): a class cls(s, a, b, c, d) supported on {−1, 2, 3, 73, 97} is a square of an
  integer only for the trivial bit vector (so classes are determined by their bits).
    okNonSq N         some modulus q = 2, …, 61 has N mod q a non-square (finite search, rfl)
    not_sq_mod        isSq q (N mod q) = false  ⇒  m² ≠ N
    ne_sq_pos         T = N with okNonSq N  ⇒  T ≠ m²
    ne_sq_neg         T negative  ⇒  T ≠ m²
    cls_sq            cls β = m²  ⇒  β = 0     (32 cases)
  Lean 4 core plus bsd/SqRes (isSq_of, mod_rel, PM), bsd/SqClass.
-/
import bsd.SqRes
import bsd.SqClass

namespace SqUnique
open LibGcd LibInt SqRes Res97b

def okNonSq (N : Nat) : Bool := anyBelow (fun q => !isSq (q + 2) (N % (q + 2))) 60

theorem not_sq_mod (p N : Nat) (hp : 0 < p) (ht : isSq p (N % p) = false) (m : Int) (h : Int.ofNat N = m * m) :
    False := by
  obtain ⟨mn, hmn⟩ := pm_exists m
  have e := pm_sq hmn
  have hS : IDv (Int.ofNat p) (Int.ofNat N - Int.ofNat (mn * mn)) := ⟨0, by rw [h, e]; lib_int⟩
  have hs := isSq_of p hp (Int.ofNat N) mn (N % p) (Nat.mod_lt _ hp) hS (mod_rel p hp N)
  rw [ht] at hs
  exact Bool.noConfusion hs

theorem isSq_false {p r : Nat} (h : (!isSq p r) = true) : isSq p r = false := by
  cases e : isSq p r with
  | false => rfl
  | true => rw [e] at h; exact Bool.noConfusion h

theorem ne_sq_pos {T : Int} {N : Nat} (e : T = Int.ofNat N) (hN : okNonSq N = true) (m : Int) : T ≠ m * m := by
  intro h
  obtain ⟨q, _, hq⟩ := any_below_ex _ 60 hN
  exact not_sq_mod (q + 2) N (Nat.succ_pos _) (isSq_false hq) m (e.symm.trans h)

theorem ne_sq_neg {T : Int} {k : Nat} (e : T = Int.negSucc k) (m : Int) : T ≠ m * m := by
  intro h
  obtain ⟨mn, hmn⟩ := pm_exists m
  have e2 : Int.ofNat (mn * mn) = -Int.ofNat (k + 1) := by rw [← pm_sq hmn, ← h, e]; rfl
  obtain ⟨_, e3⟩ := neg_zero e2
  exact Nat.noConfusion e3

/-- **Only the trivial class is a square.** -/
theorem cls_sq (s a b c d : Bool) (m : Int) (h : SqClass.cls s a b c d = m * m) :
    s = false ∧ a = false ∧ b = false ∧ c = false ∧ d = false := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact absurd h (ne_sq_pos rfl rfl m)
    | exact absurd h (ne_sq_neg rfl m)

end SqUnique

#print axioms SqUnique.not_sq_mod
#print axioms SqUnique.isSq_false
#print axioms SqUnique.ne_sq_pos
#print axioms SqUnique.ne_sq_neg
#print axioms SqUnique.cls_sq
