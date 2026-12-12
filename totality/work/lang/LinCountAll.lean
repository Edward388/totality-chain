/-
  lang/LinCountAll — T51 / G4 (b1) at all n, (pp2) step (h3): **a nonzero linear form over 𝔽_p takes each value p times**:
  for p = j + 2 prime and u, v, c ∈ ℤ/p with v ≠ 0 (lin_count) or u ≠ 0 (lin_count_u),
    #{(s, t) ∈ (ℤ/p)² : s u + t v = c} = p.
  For each s the unique t is (c − s u) v^(p−2) (lang/ZMod.inv_exists); then lang/CMInert.complete_allZ.
  Every prime, p = 2 included (lang/LinCount is the odd-p form).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CMInert
import lib.IntRing
import lib.RingTac

namespace LinCountAll

open FTAChain DetChain YMChain FiniteRecChain ZMod CMInert

local notation "Z" => LibInt.intR

section
variable {G : Type} [DecidableEq G]
theorem dpos {a b : G} (h : a = b) : delta Z a b = (Z).one := ite_pos' _ _ h
theorem dneg {a b : G} (h : ¬ a = b) : delta Z a b = (Z).zero := ite_neg' _ _ h
end

theorem count_one (m : Nat) : ∀ k, sumK Z (fun _ => (Z).one) (allZ m k) = Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    show sumK Z (fun _ => (Z).one) (allZ m k ++ [mk m k]) = Int.ofNat (k + 1)
    rw [sumK_app', count_one m k]
    show Int.ofNat k + (1 + 0) = Int.ofNat (k + 1)
    rfl

section
variable (j : Nat)

local notation "R" => ring (j + 1)

theorem solve (u v c s t vi : Zp (j + 1)) (hinv : (R).mul vi v = (R).one) :
    delta Z ((R).add ((R).mul s u) ((R).mul t v)) c = delta Z t ((R).mul ((R).add c ((R).neg ((R).mul s u))) vi) := by
  cases decEq t ((R).mul ((R).add c ((R).neg ((R).mul s u))) vi) with
  | isTrue h =>
    have e : (R).add ((R).mul s u) ((R).mul t v) = c := by
      rw [h, show (R).mul ((R).mul ((R).add c ((R).neg ((R).mul s u))) vi) v
          = (R).mul ((R).add c ((R).neg ((R).mul s u))) ((R).mul vi v) by lib_ring, hinv]
      lib_ring
    rw [dpos e, dpos h]
  | isFalse h =>
    have e : ¬ (R).add ((R).mul s u) ((R).mul t v) = c := fun e => h (by
      have e1 : (R).mul t v = (R).add c ((R).neg ((R).mul s u)) := by rw [← e]; lib_ring
      have e2 : t = (R).mul ((R).mul t v) vi := by
        rw [show (R).mul ((R).mul t v) vi = (R).mul t ((R).mul vi v) by lib_ring, hinv]
        lib_ring
      rw [e2, e1])
    rw [dneg e, dneg h]

theorem lin_count (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (u v c : Zp (j + 1)) (hv : v ≠ (R).zero) :
    sumK Z (fun s => sumK Z (fun t => delta Z ((R).add ((R).mul s u) ((R).mul t v)) c) (allZ (j + 1) (j + 1 + 1)))
      (allZ (j + 1) (j + 1 + 1)) = Int.ofNat (j + 1 + 1) := by
  have hinv := inv_exists j hpr v hv
  rw [sumK_ext Z _ (fun _ => (Z).one) (fun s => by
    rw [sumK_ext Z _ _ (fun t => solve j u v c s t _ hinv)]
    exact complete_allZ (j + 1) Z _)]
  exact count_one (j + 1) (j + 1 + 1)

theorem lin_count_u (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (u v c : Zp (j + 1)) (hu : u ≠ (R).zero) :
    sumK Z (fun s => sumK Z (fun t => delta Z ((R).add ((R).mul s u) ((R).mul t v)) c) (allZ (j + 1) (j + 1 + 1)))
      (allZ (j + 1) (j + 1 + 1)) = Int.ofNat (j + 1 + 1) := by
  rw [sumK_swap]
  rw [sumK_ext Z _ (fun t => sumK Z (fun s => delta Z ((R).add ((R).mul t v) ((R).mul s u)) c) (allZ (j + 1) (j + 1 + 1)))
    (fun t => sumK_ext Z _ _ (fun s => by rw [(R).add_comm]) _)]
  exact lin_count j hpr v u c hu

end

end LinCountAll

#print axioms LinCountAll.dpos
#print axioms LinCountAll.dneg
#print axioms LinCountAll.count_one
#print axioms LinCountAll.solve
#print axioms LinCountAll.lin_count
#print axioms LinCountAll.lin_count_u
