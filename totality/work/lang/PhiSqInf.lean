/-
  lang/PhiSqInf — T43, cycle 488: **p ≡ 1 (mod n) beyond every bound, for every squarefree n ≥ 2** (step I6).

  n = Π q over a list q :: L of distinct primes (PhiSq.Good), c = PhiSq.cs L, x = n·(B + c + 2)!.
  PhiSq.sqfree gives F with Inv(n, x, F) and x^φ ≤ c·F; x^φ ≥ x > c gives F ≥ 2 (PhiSize.two_le), so F has a prime factor r.
  Inv: x has order n in 𝔽_r and r | gN(x, n) = 1 + x·gN(x, n − 1), so r ∤ x, hence r > B + c + 2 and r odd;
  Fermat (Cyclo2l.ferm1) gives x^(r−1) = 1, so n | r − 1.
    allDv_mul, allDv_pr, ph_pos, pow_ge, dv_pow1   small facts
    inf_sq                                          ∀ B ∃ prime p + 1 > B with n | p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PhiSq
import lang.TwoPrimeInf
import lang.Cyclo2l

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv InfSplit

theorem allDv_mul (z : Nat) : ∀ L y, AllDv L y → AllDv L (z * y)
  | [], _, _ => trivial
  | _ :: L, y, ⟨h, hL⟩ => ⟨dv_mul_left _ _ _ h, allDv_mul z L y hL⟩

theorem allDv_pr : ∀ L, AllDv L (pr L)
  | [] => trivial
  | j :: L => ⟨⟨pr L, rfl⟩, by
      show AllDv L (pr L * (j + 1 + 1))
      rw [Nat.mul_comm]; exact allDv_mul _ L _ (allDv_pr L)⟩

theorem ph_pos (j : Nat) : ∀ L, 1 ≤ ph j L
  | [] => Nat.le_add_left 1 j
  | k :: L => Nat.le_trans (ph_pos k L) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 j)))

theorem pow_ge (x : Nat) (hx : 1 ≤ x) (e : Nat) (he : 1 ≤ e) : x ≤ x ^ e := by
  obtain ⟨e', he'⟩ := le_dest2 1 e he
  rw [← he']
  show x ≤ x ^ e' * x
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Nat.mul_le_mul (pow_pos' x hx e') (Nat.le_refl x))

theorem dv_pow1 (r F : Nat) (h : Dv r F) : Dv (r ^ (0 + 1)) F := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.trans (congrArg (q * ·) (Nat.one_mul r).symm)⟩

theorem inf_sq (j : Nat) (L : List Nat) (hG : Good (j :: L)) (B : Nat) :
    ∃ p, (∀ k, Dv k (p + 1) → k = 1 ∨ k = p + 1) ∧ B < p + 1 ∧ Dv (pr (j :: L)) p := by
  obtain ⟨f, hf⟩ := fac_pos (B + cs L + 2)
  have hxB : ∀ q, 1 ≤ q → q ≤ B + cs L + 2 → Dv q (pr (j :: L) * (f + 1)) := fun q h1 h2 => by
    rw [← hf]; exact dv_mul_left _ _ _ (dv_fac _ q h1 h2)
  have hxA : AllDv (j :: L) (pr (j :: L) * (f + 1)) := by
    rw [Nat.mul_comm]; exact allDv_mul _ _ _ (allDv_pr (j :: L))
  have hx1 : 1 ≤ pr (j :: L) * (f + 1) := Nat.mul_le_mul (pr_pos (j :: L)) (Nat.le_add_left 1 f)
  generalize hxdef : pr (j :: L) * (f + 1) = x at hxB hxA hx1
  -- c + 2 ≤ x
  have hcx : cs L + 2 ≤ x := by
    obtain ⟨x', hx'⟩ := le_dest2 1 x hx1
    have hd := hxB (cs L + 2) (Nat.le_add_left 1 (cs L + 1)) (Nat.le_add_left _ B)
    rw [← hx'] at hd
    obtain ⟨k, hk⟩ := dv_le _ x' hd
    rw [← hx', ← hk]; exact Nat.le_add_right _ _
  obtain ⟨x'', hx''⟩ := le_dest2 2 x (Nat.le_trans (Nat.le_add_left 2 (cs L)) hcx)
  rw [← hx''] at hxA
  obtain ⟨F, I, l, _⟩ := sqfree j L hG x'' hxA
  rw [show x'' + 1 + 1 = x from hx''] at I l
  have hC : cs L < x ^ ph j L :=
    Nat.le_trans (Nat.le_add_right (cs L + 1) 1) (Nat.le_trans hcx (pow_ge x hx1 _ (ph_pos j L)))
  have hF2 := PhiSize.two_le _ _ _ l hC
  obtain ⟨F', hF'⟩ := le_dest2 2 F hF2
  obtain ⟨r, hrF, hmin⟩ := lp_exists F'
  have hpr := lp_prime _ r hrF hmin
  rw [hF'] at hrF
  obtain ⟨hO, hg⟩ := (I r 0 hpr).1 (dv_pow1 _ _ hrF)
  -- r ∤ x
  have hn2 : 2 ≤ pr (j :: L) := Nat.le_trans (Nat.le_add_left 2 j) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right (j + 1 + 1) (pr_pos L)))
  obtain ⟨n', hn'⟩ := le_dest2 1 _ (Nat.le_trans (Nat.le_add_left 1 1) hn2)
  have hrx : Dv (r + 1 + 1) x → False := fun hd => by
    have hg1 : Dv (r + 1 + 1) (gN x (pr (j :: L))) := dv_base _ 0 _ hg
    rw [← hn', Nat.add_comm n' 1, gN_one] at hg1
    exact dv_one_absurd r (dv_sub (r + 1) (x * gN x n') 1 (dv_trans _ _ _ hd ⟨gN x n', Nat.mul_comm _ _⟩)
      (by rw [Nat.add_comm (x * gN x n') 1]; exact hg1))
  rcases EveryPrime.nat_even_odd r with ⟨i, hi⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : r + 1 + 1 = 2 := by
      cases hpr 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hrx
    exact hrx (hxB 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 _))
  · subst hm
    have hX0 : emb (ring (2 * m + 1 + 1)) x ≠ (ring (2 * m + 1 + 1)).zero := fun e => hrx (dv_of_emb _ _ e)
    have hXq := Cyclo2l.ferm1 m hpr _ hX0
    refine ⟨2 * m + 1 + 1, hpr, ?_, hO.2 _ hXq⟩
    cases Nat.lt_or_ge B (2 * m + 1 + 1 + 1) with
    | inl h => exact h
    | inr h => exact absurd (hxB _ (Nat.le_add_left 1 _) (Nat.le_trans h (Nat.le_trans (Nat.le_add_right B (cs L)) (Nat.le_add_right _ 2)))) hrx

end PhiSq

#print axioms PhiSq.allDv_mul
#print axioms PhiSq.allDv_pr
#print axioms PhiSq.ph_pos
#print axioms PhiSq.pow_ge
#print axioms PhiSq.dv_pow1
#print axioms PhiSq.inf_sq
