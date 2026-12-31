/-
  lib/DivSum.lean — T46 shared library, cycle 183: reindexing divisor sums d ↦ n/d.

    cof n d            n / d (the verified quotient LibVal.qr)
    cof_spec           d ∣ n, d > 0 ⇒ d · cof n d = n
    cof_mem, cof_inv   the complementary divisor is a divisor, and its complement is itself
    divsum_flip        Σ_{d ∣ n} f d = Σ_{d ∣ n} f (n/d)      (values in any commutative ring)
  Lean 4 core only, no axioms.
-/
import lib.DivisorsDist
import lib.CharOrth

namespace LibDivSum
open LibMod LibVal LibDivs LibDivsDist LibSum

def cof (n d : Nat) : Nat := (qr d n).1

theorem cof_spec {n d : Nat} (hd : 0 < d) (h : d ∣ n) : d * cof n d = n := by
  unfold cof
  rw [(qr_spec hd n).1]
  have hs := spec d n
  rw [md_zero_of_dvd hd h] at hs
  generalize dv d n = q at hs ⊢
  calc d * q = d * q + 0 := by lib_nat
    _ = n := hs.symm

theorem cof_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) : 0 < cof n d := by
  cases hc : cof n d with
  | succ c => exact Nat.succ_le_succ (Nat.zero_le c)
  | zero =>
    have := cof_spec hd h
    rw [hc] at this
    have z : n = 0 := by rw [← this]; lib_nat
    rw [z] at hn; exact absurd hn (Nat.lt_irrefl 0)

theorem cof_dvd {n d : Nat} (hd : 0 < d) (h : d ∣ n) : cof n d ∣ n := by
  have e := cof_spec hd h
  generalize cof n d = c at e ⊢
  exact ⟨d, by rw [← e]; lib_nat⟩

theorem cof_inv {n d : Nat} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) : cof n (cof n d) = d := by
  have hc := cof_pos hn hd h
  have e1 := cof_spec hd h
  have e2 := cof_spec hc (cof_dvd hd h)
  -- c · cof n c = n = d · c ⇒ cof n c = d
  generalize cof n (cof n d) = c' at e2 ⊢
  generalize cof n d = c at e1 e2 hc ⊢
  apply LibBurnside.nat_cancel hc
  calc c' * c = c * c' := by lib_nat
    _ = n := e2
    _ = d * c := e1.symm

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R)

/-- **Flipping a divisor sum.** -/
theorem divsum_flip (n : Nat) (hn : 0 < n) (f : Nat → R) :
    sum (toSemi K) f (divs n) = sum (toSemi K) (fun d => f (cof n d)) (divs n) := by
  rw [show sum (toSemi K) (fun d => f (cof n d)) (divs n) = sum (toSemi K) f ((divs n).map (cof n)) from
    (sum_map (toSemi K) f (cof n) (divs n)).symm]
  apply LibCharOrth.sum_dist_eq K f _ _ (divs_dist n)
  · apply LibDist.dist_map
    · exact divs_dist n
    · intro x y hx hy e
      have ⟨hx1, hxd⟩ := mem_divs hx
      have ⟨hy1, hyd⟩ := mem_divs hy
      rw [← cof_inv hn hx1 hxd, ← cof_inv hn hy1 hyd, e]
  · intro x hx
    have ⟨h1, hd⟩ := mem_divs hx
    have := divs_of hn (cof_pos hn h1 hd) (cof_dvd h1 hd)
    rw [← cof_inv hn h1 hd] at hx
    exact LibList.mem_map_of' (cof n) (divs_of hn (cof_pos hn h1 hd) (cof_dvd h1 hd)) |> fun h' => by
      rw [cof_inv hn h1 hd] at h'; exact h'
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := LibList.mem_map_ex hy
    have ⟨h1, hd⟩ := mem_divs hx
    exact divs_of hn (cof_pos hn h1 hd) (cof_dvd h1 hd)

end LibDivSum

#print axioms LibDivSum.cof_inv
#print axioms LibDivSum.divsum_flip

#print axioms LibDivSum.cof_spec
#print axioms LibDivSum.cof_pos
#print axioms LibDivSum.cof_dvd
